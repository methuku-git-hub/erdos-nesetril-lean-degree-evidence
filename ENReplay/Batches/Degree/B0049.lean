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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P004
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows03136

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨127, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-398925) 67108864, #[(⟨5, 127, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 955, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01756, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v07478, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07871, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07872, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08140, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v10975, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11260, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11261, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11610, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10975, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11260, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11261, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11610, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11775, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11835, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11836, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11907, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowDirectOK pattern0 sizeOK0 2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-398925) 67108864, #[(⟨5, 127, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 955, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def row2 : WeightedRow := ⟨mkRat (-398925) 67108864, #[(⟨5, 127, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 955, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-161971) 16777216, #[(⟨6, 255, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3071, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7103, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7167, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15295, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04376, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16075, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16117, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v17197, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17418, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17197, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17418, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19293, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19844, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17197, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17418, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19293, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19844, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19293, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19844, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20914, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21068, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17497, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17592, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20314, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20598, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20314, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20598, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21229, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21351, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20314, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20598, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21229, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21351, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21229, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21351, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21450, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21502, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (336185) 67108864, #[(⟨6, 255, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3071, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7165, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7167, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15357, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16382, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04375, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16097, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v16117, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v17352, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17418, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17352, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17418, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19760, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19844, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17352, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17418, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19760, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19844, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19760, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19844, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21041, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21068, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17553, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17592, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20502, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20598, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20502, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20598, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21300, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21351, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20502, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20598, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21300, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21351, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21300, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21351, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21477, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21502, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-186893) 67108864, #[(⟨6, 255, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15293, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04374, ⟨#[0, 1, 4, 3, 2, 5], #[0, 1, 4, 3, 2, 5]⟩), (EN.Certificate.SharedKeys.v17080, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17197, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17352, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17418, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19225, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19293, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19760, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19844, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19225, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19293, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19760, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19844, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v20893, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20914, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21041, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21068, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20236, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20314, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20502, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20598, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v21187, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21229, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21300, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21351, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21187, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21229, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21300, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21351, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21416, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21450, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21477, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21502, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowDirectOK pattern5 sizeOK5 2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-186893) 67108864, #[(⟨6, 255, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15293, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def row7 : WeightedRow := ⟨mkRat (-186893) 67108864, #[(⟨6, 255, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15293, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-180303) 33554432, #[(⟨6, 255, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3899, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7933, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15805, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16318, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04373, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17465, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17497, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17553, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17592, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20236, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20314, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20502, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20598, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20236, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20314, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20502, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20598, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21187, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21229, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21300, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21351, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20236, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20314, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20502, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20598, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21187, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21229, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21300, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21351, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21187, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21229, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21300, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21351, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21416, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21450, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21477, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21502, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowDirectOK pattern8 sizeOK8 5 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨127, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (17061) 8388608, #[(⟨5, 127, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01774, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04382, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04473, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v07878, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08146, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07891, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08152, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v11274, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11623, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07891, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v08152, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v11274, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11623, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11280, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11629, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11846, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11917, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-170279) 33554432, #[(⟨5, 127, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01773, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04392, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04473, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v07896, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08146, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07903, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08152, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v11286, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11623, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07903, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v08152, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v11286, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11623, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11292, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11629, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11851, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11917, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (76153) 33554432, #[(⟨5, 127, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01772, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07484, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07878, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07896, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08146, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v10982, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11274, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11286, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11623, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10982, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11274, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11286, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11623, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11781, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11846, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11851, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11917, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-172475) 16777216, #[(⟨5, 127, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01771, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07491, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v07891, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v07903, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08152, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v10982, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11274, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11286, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11623, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10988, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11280, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11292, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11629, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11781, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11846, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11851, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11917, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowDirectOK pattern12 sizeOK12 3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-172475) 16777216, #[(⟨5, 127, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-568861) 33554432, #[(⟨6, 255, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04382, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16076, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16118, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v17198, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17419, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17200, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17420, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19295, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19846, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17200, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17420, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19295, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19846, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19296, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19847, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20916, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21070, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17499, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17595, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20316, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20600, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20318, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20602, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21231, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21353, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20318, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20602, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21231, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21353, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21233, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21355, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21451, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21503, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-151897) 16777216, #[(⟨6, 255, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04381, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16098, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v16118, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v17353, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17419, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17354, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17420, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19761, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19846, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17354, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17420, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19761, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19846, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19762, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19847, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21042, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21070, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17555, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17595, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20503, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20600, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20505, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20602, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21301, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21353, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20505, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20602, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21301, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21353, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21303, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21355, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21478, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21503, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows03136
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03152

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-223223) 33554432, #[(⟨6, 255, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2939, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15293, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04380, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17081, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17198, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17353, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17419, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19226, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19295, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19761, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19846, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19226, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19295, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19761, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19846, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v20894, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20916, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21042, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21070, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20237, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20316, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20503, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20600, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v21188, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21231, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21301, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21353, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21188, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21231, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21301, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21353, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21417, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21451, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21478, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21503, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-291787) 16777216, #[(⟨6, 255, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04379, ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v17082, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17200, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17354, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17420, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19226, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19295, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19761, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19846, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19227, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19296, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19762, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19847, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20894, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20916, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21042, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21070, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20239, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20318, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20505, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20602, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21188, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21231, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21301, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21353, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21190, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21233, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21303, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21355, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21417, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21451, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21478, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21503, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowDirectOK pattern1 sizeOK1 3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-291787) 16777216, #[(⟨6, 255, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-43391) 8388608, #[(⟨6, 255, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3899, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7871, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04378, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17467, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17499, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17555, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17595, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20237, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20316, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20503, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20600, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20239, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20318, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20505, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20602, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21188, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21231, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21301, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21353, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20239, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20318, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20505, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20602, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21188, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21231, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21301, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21353, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21190, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21233, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21303, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21355, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21417, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21451, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21478, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21503, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨255, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (521057) 67108864, #[(⟨6, 255, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3071, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7103, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7167, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15295, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7935, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15807, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15871, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16319, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04387, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16077, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16119, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v17201, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17421, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17201, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17421, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19297, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19848, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17201, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17421, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19297, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19848, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19297, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19848, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20917, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21071, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17498, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17594, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20317, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20601, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20317, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20601, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21232, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21354, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20317, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20601, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21232, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21354, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21232, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21354, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21452, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21504, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨255, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-194851) 33554432, #[(⟨6, 255, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3071, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7165, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7167, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15357, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7935, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15869, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15871, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16382, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04386, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16099, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v16119, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v17355, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17421, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17355, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17421, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19763, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19848, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17355, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17421, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19763, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19848, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19763, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19848, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21043, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21071, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17554, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17594, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20504, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20601, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20504, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20601, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21302, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21354, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20504, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20601, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21302, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21354, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21302, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21354, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21479, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21504, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨255, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (146245) 67108864, #[(⟨6, 255, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15293, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04385, ⟨#[0, 1, 4, 3, 2, 5], #[0, 1, 4, 3, 2, 5]⟩), (EN.Certificate.SharedKeys.v17083, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17201, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17355, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17421, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19228, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19297, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19763, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19848, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19228, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19297, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19763, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19848, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v20895, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20917, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21043, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21071, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20238, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20317, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20504, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20601, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v21189, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21232, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21302, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21354, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21189, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21232, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21302, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21354, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21418, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21452, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21479, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21504, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowDirectOK pattern6 sizeOK6 2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (146245) 67108864, #[(⟨6, 255, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15293, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def row8 : WeightedRow := ⟨mkRat (146245) 67108864, #[(⟨6, 255, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15293, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨255, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-118843) 16777216, #[(⟨6, 255, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3899, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7871, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7933, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7935, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15805, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15807, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15869, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15871, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16318, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04384, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17466, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17498, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17554, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17594, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20238, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20317, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20504, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20601, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20238, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20317, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20504, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20601, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21189, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21232, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21302, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21354, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20238, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20317, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20504, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20601, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21189, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21232, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21302, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21354, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21189, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21232, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21302, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21354, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21418, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21452, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21479, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21504, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1039313) 67108864, #[(⟨5, 127, 0, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01769, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04393, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04472, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v07897, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08145, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07904, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08151, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v11287, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11622, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07904, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v08151, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v11287, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11622, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11293, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11628, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11852, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11916, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-997805) 67108864, #[(⟨5, 127, 0, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01773, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04381, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04472, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v07877, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08145, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07890, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08151, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v11273, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11622, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07890, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v08151, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v11273, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11622, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11279, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11628, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11845, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11916, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-824289) 67108864, #[(⟨5, 127, 0, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 955, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01768, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07483, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07877, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07897, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08145, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v10981, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11273, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11287, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11622, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10981, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11273, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11287, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11622, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11780, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11845, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11852, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11916, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-641107) 67108864, #[(⟨5, 127, 0, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 955, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01767, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07490, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v07890, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v07904, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08151, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v10981, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11273, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11287, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11622, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10987, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11279, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11293, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11628, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11780, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11845, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11852, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11916, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowDirectOK pattern13 sizeOK13 3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-641107) 67108864, #[(⟨5, 127, 0, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 955, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨255, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-81847) 8388608, #[(⟨6, 255, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04393, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16078, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16120, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v17202, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17422, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17203, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17423, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19298, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19850, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17203, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17423, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19298, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19850, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19299, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19851, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20918, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21073, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17500, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17597, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20319, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20604, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20320, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20605, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21234, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21357, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20320, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20605, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21234, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21357, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21235, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21358, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21455, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21508, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows03152
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03168

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨255, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (188161) 33554432, #[(⟨6, 255, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04392, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16098, ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16120, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v17356, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17422, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17358, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17423, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19765, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19850, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17358, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17423, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19765, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19850, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19766, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19851, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21045, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21073, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17555, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17597, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20507, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20604, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20508, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20605, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21305, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21357, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20508, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20605, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21305, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21357, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21306, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21358, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21483, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21508, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨255, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-113085) 67108864, #[(⟨6, 255, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2939, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15293, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04391, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17084, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17202, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17356, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17422, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19229, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19298, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19765, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19850, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19229, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19298, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19765, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19850, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v20896, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20918, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21045, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21073, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20240, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20319, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20507, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20604, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v21191, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21234, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21305, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21357, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21191, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21234, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21305, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21357, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21421, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21455, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21483, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21508, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨255, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-66471) 67108864, #[(⟨6, 255, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04390, ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v17085, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17203, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17358, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17423, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19229, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19298, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19765, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19850, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19230, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19299, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19766, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19851, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20896, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20918, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21045, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21073, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20241, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20320, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20508, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20605, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21191, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21234, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21305, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21357, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21192, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21235, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21306, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21358, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21421, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21455, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21483, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21508, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowDirectOK pattern2 sizeOK2 3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-66471) 67108864, #[(⟨6, 255, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨255, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1189807) 67108864, #[(⟨6, 255, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3899, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7871, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04389, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17468, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17500, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17555, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17597, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20240, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20319, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20507, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20604, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20241, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20320, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20508, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20605, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21191, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21234, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21305, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21357, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20241, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20320, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20508, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20605, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21191, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21234, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21305, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21357, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21192, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21235, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21306, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21358, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21421, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21455, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21483, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21508, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowDirectOK pattern4 sizeOK4 5 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨127, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-624277) 67108864, #[(⟨5, 127, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01790, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04399, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04478, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v07916, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08162, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07987, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08202, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v11346, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11686, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07987, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v08202, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v11346, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11686, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11400, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11737, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11863, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11927, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-72315) 16777216, #[(⟨5, 127, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01789, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04440, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04478, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v08026, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08162, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08046, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08202, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v11426, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11686, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08046, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v08202, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v11426, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11686, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11459, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11737, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11886, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11927, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (545597) 67108864, #[(⟨5, 127, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01788, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07502, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07916, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08026, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08162, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v11001, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11346, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11426, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11686, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11001, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11346, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11426, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11686, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11792, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11863, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11886, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11927, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (154991) 33554432, #[(⟨5, 127, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01787, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07534, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v07987, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08046, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08202, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v11001, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11346, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11426, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11686, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11052, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11400, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11459, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11737, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11792, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11863, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11886, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11927, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowDirectOK pattern8 sizeOK8 3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (154991) 33554432, #[(⟨5, 127, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1595145) 33554432, #[(⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04399, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16079, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16121, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v17205, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17425, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17218, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17433, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19308, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19861, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17218, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17433, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19308, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19861, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19317, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19871, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20920, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21075, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17507, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17610, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20331, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20617, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20344, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20632, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21238, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21361, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20344, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20632, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21238, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21361, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21244, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21368, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21456, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21509, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-2669325) 67108864, #[(⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04398, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16100, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v16121, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v17360, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17425, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17367, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17433, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19768, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19861, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17367, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17433, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19768, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19861, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19778, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19871, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21047, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21075, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17562, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17610, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20511, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20617, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20526, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20632, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21309, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21361, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20526, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20632, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21309, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21361, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21327, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21368, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21484, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21509, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (106317) 8388608, #[(⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2939, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15293, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04397, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17087, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17205, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17360, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17425, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19232, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19308, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19768, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19861, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19232, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19308, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19768, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19861, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v20898, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20920, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21047, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21075, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20244, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20331, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20511, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20617, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v21195, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21238, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21309, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21361, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21195, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21238, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21309, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21361, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21422, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21456, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21484, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21509, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-589) 2097152, #[(⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04396, ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v17093, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17218, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17367, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17433, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19232, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19308, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19768, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19861, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19241, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19317, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19778, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19871, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20898, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20920, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21047, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21075, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20257, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20344, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20526, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20632, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21195, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21238, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21309, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21361, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21211, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21244, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21327, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21368, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21422, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21456, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21484, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21509, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowDirectOK pattern13 sizeOK13 3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-589) 2097152, #[(⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-22377) 33554432, #[(⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3899, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7871, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04395, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17474, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17507, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17562, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17610, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20244, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20331, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20511, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20617, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20257, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20344, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20526, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20632, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21195, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21238, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21309, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21361, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20257, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20344, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20526, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20632, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21195, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21238, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21309, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21361, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21211, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21244, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21327, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21368, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21422, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21456, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21484, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21509, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowDirectOK pattern15 sizeOK15 5 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 5 row15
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

end EN.Certificate.ReplayDegreeRows.Rows03168
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03184

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨127, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (57103) 8388608, #[(⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01806, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04405, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04483, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v07929, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08174, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07929, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08174, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v11352, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11692, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07993, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v08207, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v11359, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11699, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11359, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11699, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11868, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11932, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (333217) 33554432, #[(⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01805, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04446, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04483, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v08033, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08174, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08033, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08174, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v11432, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11692, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08052, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v08207, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v11439, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11699, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11439, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11699, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11892, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11932, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (516767) 33554432, #[(⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 955, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01804, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v07509, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07929, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08033, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08174, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v11007, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11352, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11432, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11692, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11014, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11359, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11439, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11699, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11798, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11868, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11892, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11932, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowDirectOK pattern2 sizeOK2 2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (516767) 33554432, #[(⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 955, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨127, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-184949) 33554432, #[(⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01803, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07540, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07993, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v08052, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v08207, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v11014, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11359, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11439, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11699, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11014, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11359, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11439, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11699, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11798, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11868, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11892, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11932, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 4 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1277089) 67108864, #[(⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15295, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16319, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04405, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16080, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16122, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v17207, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17427, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17207, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17427, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19309, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19862, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17219, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17434, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19310, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19863, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19310, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19863, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20921, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21076, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17508, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17611, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20333, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20619, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20333, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20619, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21239, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21362, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20345, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20633, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21240, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21363, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21240, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21363, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21457, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21510, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-334831) 8388608, #[(⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15357, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16382, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04404, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16101, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v16122, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v17361, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17427, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17361, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17427, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19769, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19862, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17368, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17434, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19770, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19863, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19770, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19863, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21048, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21076, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17563, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17611, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20513, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20619, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20513, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20619, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21310, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21362, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20527, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20633, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21312, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21363, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21312, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21363, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21485, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21510, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-253825) 67108864, #[(⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2939, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04403, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17088, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17207, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17361, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17427, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19233, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19309, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19769, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19862, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19234, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19310, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19770, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19863, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v20899, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20921, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21048, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21076, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20246, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20333, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20513, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20619, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v21196, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21239, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21310, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21362, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21198, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21240, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21312, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21363, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21423, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21457, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21485, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21510, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowDirectOK pattern7 sizeOK7 2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-253825) 67108864, #[(⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2939, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (23777) 4194304, #[(⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15293, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04402, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17094, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17219, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17368, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17434, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19234, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19310, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19770, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19863, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19234, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19310, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19770, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19863, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20899, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20921, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21048, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21076, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20258, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20345, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20527, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20633, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21198, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21240, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21312, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21363, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21198, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21240, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21312, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21363, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21423, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21457, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21485, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21510, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (595089) 67108864, #[(⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3899, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04401, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17475, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17508, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17563, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17611, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20246, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20333, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20513, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20619, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20246, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20333, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20513, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20619, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21196, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21239, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21310, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21362, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20258, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20345, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20527, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20633, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21198, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21240, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21312, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21363, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21198, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21240, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21312, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21363, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21423, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21457, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21485, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21510, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowDirectOK pattern10 sizeOK10 5 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨255, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-949269) 33554432, #[(⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04411, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16081, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16123, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v17208, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17428, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17220, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17435, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19311, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19864, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17220, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17435, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19311, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19864, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19318, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19872, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20922, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21077, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17504, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17606, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20332, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20618, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20339, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20626, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21240, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21363, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20339, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20626, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21240, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21363, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21245, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21369, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21458, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21511, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨255, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-3375861) 67108864, #[(⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04410, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16102, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v16123, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v17362, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17428, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17369, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17435, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19771, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19864, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17369, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17435, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19771, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19864, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19779, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19872, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21049, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21077, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17558, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17606, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20512, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20618, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20520, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20626, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21311, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21363, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20520, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20626, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21311, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21363, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21321, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21369, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21486, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21511, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨255, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-62341) 33554432, #[(⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2939, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15293, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04409, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17089, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17208, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17362, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17428, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19235, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19311, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19771, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19864, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19235, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19311, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19771, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19864, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v20900, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20922, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21049, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21077, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20245, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20332, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20512, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20618, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v21197, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21240, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21311, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21363, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21197, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21240, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21311, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21363, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21424, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21458, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21486, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21511, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨255, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-409523) 33554432, #[(⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04408, ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v17095, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17220, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17369, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17435, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19235, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19311, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19771, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19864, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19242, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19318, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19779, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19872, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20900, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20922, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21049, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21077, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20252, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20339, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20520, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20626, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21197, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21240, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21311, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21363, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21206, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21245, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21321, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21369, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21424, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21458, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21486, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21511, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowDirectOK pattern14 sizeOK14 3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-409523) 33554432, #[(⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2939, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16382, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16383, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows03184
end
