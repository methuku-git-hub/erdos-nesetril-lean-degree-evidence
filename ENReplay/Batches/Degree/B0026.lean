module
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplaySevenTargets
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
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
public import EN.Certificate.ReplayCompactTargets

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows01664

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (19167) 67108864, #[(⟨6, 63, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3902, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03835, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v16191, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16203, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16347, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16376, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16360, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16384, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16616, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16648, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16815, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16840, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17166, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17205, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17173, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17212, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17391, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17425, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16815, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16840, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17166, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17205, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17173, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17212, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17391, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17425, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17483, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17502, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17568, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17599, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17574, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17605, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17623, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17640, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (19167) 67108864, #[(⟨6, 63, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3902, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03835, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v16191, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16203, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16347, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16376, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16360, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16384, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16616, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16648, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16815, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16840, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17166, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17205, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17173, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17212, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17391, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17425, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16815, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16840, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17166, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17205, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17173, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17212, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17391, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17425, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17483, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17502, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17568, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17599, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17574, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17605, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17623, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17640, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[3, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-220923) 33554432, #[(⟨3, 7, 0, 1, #[3, 0, 0]⟩, 1), (⟨3, 7, 0, 1, #[4, 0, 0]⟩, -1), (⟨4, 15, 0, 1, #[3, 0, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[3, 0, 0, 0]⟩, -2), (⟨4, 63, 0, 1, #[3, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00112, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00327, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00574, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00574, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v00716, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]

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
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[3, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (24773) 8388608, #[(⟨3, 7, 0, 1, #[3, 0, 0]⟩, 1), (⟨3, 7, 0, 1, #[3, 0, 1]⟩, -1), (⟨4, 15, 0, 3, #[0, 3, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[3, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 0, 3, 0]⟩, -1), (⟨4, 63, 0, 1, #[3, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00111, ⟨#[0, 2, 1], #[0, 2, 1]⟩), (EN.Certificate.SharedKeys.v00382, ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩), (EN.Certificate.SharedKeys.v00574, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00643, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩), (EN.Certificate.SharedKeys.v00716, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]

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
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[3, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (24773) 8388608, #[(⟨3, 7, 0, 1, #[3, 0, 0]⟩, 1), (⟨3, 7, 0, 1, #[3, 0, 1]⟩, -1), (⟨4, 15, 0, 3, #[0, 3, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[3, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 0, 3, 0]⟩, -1), (⟨4, 63, 0, 1, #[3, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00111, ⟨#[0, 2, 1], #[0, 2, 1]⟩), (EN.Certificate.SharedKeys.v00382, ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩), (EN.Certificate.SharedKeys.v00574, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00643, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩), (EN.Certificate.SharedKeys.v00716, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1910473) 33554432, #[(⟨4, 15, 0, 1, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 1, #[3, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 191, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 1, 2, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00327, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00903, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01482, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v01482, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02307, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02460, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02860, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02860, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v03371, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1568891) 67108864, #[(⟨4, 15, 0, 1, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 1, #[2, 0, 1, 0]⟩, -1), (⟨5, 59, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00326, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v01140, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v01482, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02064, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02307, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02606, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02860, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v03125, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03371, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1568891) 67108864, #[(⟨4, 15, 0, 1, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 1, #[2, 0, 1, 0]⟩, -1), (⟨5, 59, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00326, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v01140, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v01482, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02064, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02307, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02606, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02860, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v03125, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03371, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-2434807) 33554432, #[(⟨4, 15, 0, 1, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 1, #[2, 0, 0, 1]⟩, -1), (⟨5, 185, 4, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 223, 0, 3, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00325, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01985, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02460, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02606, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02860, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02606, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v02860, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v03125, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03371, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (274209) 67108864, #[(⟨5, 31, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 639, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 767, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 927, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00903, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03842, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04137, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04137, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04651, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04867, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05711, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05711, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v06867, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04867, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05711, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05711, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v06867, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07335, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07922, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07922, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08167, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-883063) 67108864, #[(⟨5, 31, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00902, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v03978, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04137, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04570, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04651, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05510, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05711, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v06667, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06867, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05510, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05711, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v06667, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06867, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07722, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07922, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08077, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08167, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-883063) 67108864, #[(⟨5, 31, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00902, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v03978, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04137, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04570, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04651, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05510, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05711, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v06667, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06867, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05510, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05711, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v06667, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06867, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07722, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07922, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08077, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08167, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-253787) 33554432, #[(⟨5, 31, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 959, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00901, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04794, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v04867, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05510, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05711, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05510, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05711, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v06667, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06867, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07225, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07335, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07722, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07922, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07722, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07922, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08077, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08167, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-253787) 33554432, #[(⟨5, 31, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 959, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00901, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04794, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v04867, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05510, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05711, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05510, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05711, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v06667, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06867, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07225, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07335, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07722, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07922, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07722, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07922, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08077, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08167, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 4 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-376499) 67108864, #[(⟨6, 63, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2303, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2431, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 2559, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2943, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 3071, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3903, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03842, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15949, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16002, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16002, ⟨#[0, 2, 1, 4, 5, 6, 3], #[0, 2, 1, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16167, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16205, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16379, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16379, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16649, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16205, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16379, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16379, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v16649, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16841, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17206, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17206, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17426, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16205, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16379, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16379, ⟨#[0, 4, 1, 5, 6, 3, 2], #[0, 2, 6, 5, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v16649, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16841, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17206, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17206, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17426, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16841, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17206, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17206, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17426, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17503, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17600, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17600, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17641, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (630527) 67108864, #[(⟨6, 63, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 251, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2431, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2558, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2559, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2942, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2943, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3070, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3071, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3966, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03841, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15976, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16002, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16153, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16167, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16349, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16379, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16617, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16649, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16349, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16379, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16617, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16649, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v17167, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17206, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17392, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17426, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16349, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16379, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16617, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16649, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v17167, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17206, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17392, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17426, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17167, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17206, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17392, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17426, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17569, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17600, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17624, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17641, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows01664
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01680

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (630527) 67108864, #[(⟨6, 63, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 251, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2431, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2558, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2559, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2942, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2943, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3070, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3071, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3966, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03841, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15976, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16002, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16153, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16167, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16349, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16379, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16617, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16649, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16349, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16379, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16617, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16649, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v17167, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17206, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17392, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17426, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16349, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16379, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16617, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16649, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v17167, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17206, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17392, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17426, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17167, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17206, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17392, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17426, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17569, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17600, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17624, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17641, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-109705) 16777216, #[(⟨6, 63, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 2943, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 3070, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3902, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3967, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03840, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v16192, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16205, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16349, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16379, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16349, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16379, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16617, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16649, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16816, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16841, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17167, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17206, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17167, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17206, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17392, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17426, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16816, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16841, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17167, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17206, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17167, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17206, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17392, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17426, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17484, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17503, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17569, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17600, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17569, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17600, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17624, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17641, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-109705) 16777216, #[(⟨6, 63, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 2943, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 3070, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3902, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3967, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03840, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v16192, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16205, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16349, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16379, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16349, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16379, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16617, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16649, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16816, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16841, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17167, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17206, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17167, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17206, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17392, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17426, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16816, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16841, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17167, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17206, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17167, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17206, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17392, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17426, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17484, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17503, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17569, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17600, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17569, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17600, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17624, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17641, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-109705) 16777216, #[(⟨6, 63, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 2943, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 3070, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3902, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3967, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03840, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v16192, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16205, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16349, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16379, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16349, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16379, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16617, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16649, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16816, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16841, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17167, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17206, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17167, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17206, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17392, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17426, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16816, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16841, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17167, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17206, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17167, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17206, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17392, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17426, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17484, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17503, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17569, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17600, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17569, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17600, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17624, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17641, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-6903633) 67108864, #[(⟨4, 15, 0, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[3, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00362, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00924, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01498, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v01577, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02323, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02448, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02839, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02957, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v03392, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-2438867) 33554432, #[(⟨4, 15, 0, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[2, 1, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00361, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01161, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v01498, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02085, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02323, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02585, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02839, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v03146, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03392, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-6113045) 67108864, #[(⟨4, 15, 0, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[2, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00360, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01203, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v01577, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02085, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02323, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02661, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v02957, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v03146, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03392, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1097647) 16777216, #[(⟨4, 15, 0, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[2, 0, 0, 1]⟩, -1), (⟨5, 185, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00359, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01878, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02448, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02585, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02839, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02661, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v02957, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v03146, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03392, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-231373) 33554432, #[(⟨5, 31, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00924, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03848, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04143, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04167, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04657, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04862, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05704, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05751, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v06874, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04873, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05718, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05758, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06881, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07342, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07929, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07961, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08174, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (702947) 67108864, #[(⟨5, 31, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00923, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03985, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04143, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04577, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04657, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05503, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05704, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v06674, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06874, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05517, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05718, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v06681, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06881, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07729, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07929, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08084, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08174, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (1073611) 67108864, #[(⟨5, 31, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00922, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04010, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04167, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04577, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04657, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05552, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05751, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v06674, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06874, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05594, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v05758, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06681, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06881, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07761, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07961, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08084, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08174, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-893871) 33554432, #[(⟨5, 31, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00921, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04763, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v04862, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05503, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05704, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05552, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05751, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v06674, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06874, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07232, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07342, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07729, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07929, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07761, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07961, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08084, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08174, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-375693) 67108864, #[(⟨5, 31, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00920, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04801, ⟨#[0, 2, 3, 5, 1, 4], #[0, 4, 1, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v04873, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05517, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05718, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05594, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v05758, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06681, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06881, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07232, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07342, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07729, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07929, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07761, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07961, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08084, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08174, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 4 ⟨63, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (729625) 67108864, #[(⟨6, 63, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03848, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15950, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16003, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16007, ⟨#[0, 2, 1, 4, 5, 6, 3], #[0, 2, 1, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16168, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16204, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16378, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16385, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16650, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16206, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16380, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16386, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16651, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16842, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17207, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17213, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17427, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16206, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16380, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16386, ⟨#[0, 3, 2, 5, 6, 4, 1], #[0, 6, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16651, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16842, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17207, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17213, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17427, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16843, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17208, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17214, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17428, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17504, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17601, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17606, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17642, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨63, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (689711) 33554432, #[(⟨6, 63, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03847, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15977, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16003, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16154, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16168, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16348, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16378, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16618, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16650, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16350, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16380, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16619, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16651, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v17168, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17207, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17393, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17427, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16350, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16380, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16619, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16651, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v17168, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17207, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17393, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17427, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17169, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17208, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17394, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17428, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17570, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17601, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17625, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17642, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨63, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-515199) 16777216, #[(⟨6, 63, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 251, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03846, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15981, ⟨#[0, 2, 1, 4, 5, 6, 3], #[0, 2, 1, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16007, ⟨#[0, 2, 1, 4, 5, 6, 3], #[0, 2, 1, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16154, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16168, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16355, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16385, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16618, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16650, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16361, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v16386, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16619, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16651, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v17174, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17213, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17393, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17427, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16361, ⟨#[0, 4, 1, 5, 6, 3, 2], #[0, 2, 6, 5, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v16386, ⟨#[0, 3, 2, 5, 6, 4, 1], #[0, 6, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16619, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16651, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v17174, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17213, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17393, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17427, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17175, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17214, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17394, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17428, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17575, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17606, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17625, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17642, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows01680
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01696

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨63, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (642587) 33554432, #[(⟨6, 63, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2359, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3902, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03845, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16187, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16204, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16348, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16378, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16355, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16385, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16618, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16650, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16817, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16842, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17168, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17207, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17174, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17213, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17393, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17427, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16817, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16842, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17168, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17207, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17174, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17213, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17393, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17427, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17485, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17504, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17570, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17601, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17575, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17606, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17625, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17642, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨63, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (5783) 16777216, #[(⟨6, 63, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03844, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16193, ⟨#[0, 2, 3, 5, 1, 6, 4], #[0, 4, 1, 2, 6, 3, 5]⟩), (EN.Certificate.SharedKeys.v16206, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16350, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16380, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16361, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v16386, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16619, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16651, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16817, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16842, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17168, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17207, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17174, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17213, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17393, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17427, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16818, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v16843, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17169, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17208, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17175, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17214, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17394, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17428, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17485, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17504, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17570, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17601, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17575, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17606, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17625, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17642, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨63, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (5783) 16777216, #[(⟨6, 63, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03844, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16193, ⟨#[0, 2, 3, 5, 1, 6, 4], #[0, 4, 1, 2, 6, 3, 5]⟩), (EN.Certificate.SharedKeys.v16206, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16350, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16380, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16361, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v16386, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16619, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16651, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16817, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16842, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17168, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17207, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17174, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17213, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17393, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17427, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16818, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v16843, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17169, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17208, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17175, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17214, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17394, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17428, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17485, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17504, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17570, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17601, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17575, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17606, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17625, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17642, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[0, 0, 3]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1145393) 67108864, #[(⟨3, 7, 0, 1, #[0, 0, 3]⟩, 1), (⟨3, 7, 0, 1, #[0, 0, 4]⟩, -1), (⟨4, 15, 0, 3, #[3, 0, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 3, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 3, 0, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 0, 3, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00095, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00397, ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩), (EN.Certificate.SharedKeys.v00559, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v00653, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩), (EN.Certificate.SharedKeys.v00702, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]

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
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[0, 0, 3]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-818429) 67108864, #[(⟨3, 7, 0, 1, #[0, 0, 3]⟩, 1), (⟨3, 7, 0, 1, #[1, 0, 3]⟩, -1), (⟨4, 15, 0, 1, #[0, 0, 3, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 3, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 0, 3, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 0, 3, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00103, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00313, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00549, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00559, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v00702, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]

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
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[0, 0, 3]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1681719) 67108864, #[(⟨3, 7, 0, 1, #[0, 0, 3]⟩, 1), (⟨3, 7, 0, 1, #[0, 1, 3]⟩, -1), (⟨4, 15, 0, 3, #[0, 0, 3, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 3, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 0, 3, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 0, 3, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00098, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00372, ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩), (EN.Certificate.SharedKeys.v00549, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00653, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩), (EN.Certificate.SharedKeys.v00702, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-259541) 67108864, #[(⟨4, 15, 0, 3, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[3, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00397, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00940, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01519, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v01598, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02344, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02476, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02902, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v03020, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v03463, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1052003) 67108864, #[(⟨4, 15, 0, 3, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[2, 1, 0, 0]⟩, -1), (⟨5, 59, 0, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00396, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01134, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01519, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02106, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02344, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02600, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02902, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v03217, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03463, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (481205) 67108864, #[(⟨4, 15, 0, 3, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[2, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00395, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01215, ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v01598, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02106, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02344, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02749, ⟨#[1, 4, 0, 2, 3], #[2, 0, 3, 4, 1]⟩), (EN.Certificate.SharedKeys.v03020, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v03217, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03463, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-65517) 8388608, #[(⟨4, 15, 0, 3, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[2, 0, 0, 1]⟩, -1), (⟨5, 185, 4, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00394, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v02005, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02476, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02600, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02902, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02749, ⟨#[1, 4, 0, 2, 3], #[2, 0, 3, 4, 1]⟩), (EN.Certificate.SharedKeys.v03020, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v03217, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03463, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-495877) 67108864, #[(⟨5, 31, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 927, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00940, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03853, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04149, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04173, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04663, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04879, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05732, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05779, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06909, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04879, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05732, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05779, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06909, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07355, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07948, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07980, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08196, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (218615) 16777216, #[(⟨5, 31, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00939, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03991, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04149, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04583, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04663, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05531, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05732, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v06709, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06909, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05531, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05732, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v06709, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06909, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07748, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07948, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08106, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08196, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-275481) 33554432, #[(⟨5, 31, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00938, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04016, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04173, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04583, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04663, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05608, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05779, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06709, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06909, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05608, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v05779, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06709, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06909, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07780, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07980, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08106, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08196, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-547279) 67108864, #[(⟨5, 31, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00937, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04815, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v04879, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05531, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05732, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05608, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05779, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06709, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06909, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07245, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07355, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07748, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07948, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07780, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07980, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08106, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08196, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-547279) 67108864, #[(⟨5, 31, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00937, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04815, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v04879, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05531, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05732, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05608, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05779, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06709, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06909, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07245, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07355, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07748, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07948, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07780, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07980, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08106, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08196, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 4 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-365655) 67108864, #[(⟨6, 63, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2431, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2431, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2559, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2879, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2943, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2943, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3071, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3903, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03853, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15951, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16004, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16008, ⟨#[0, 2, 1, 4, 5, 6, 3], #[0, 2, 1, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16169, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16207, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16382, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16389, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16655, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16207, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16382, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16389, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16655, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16845, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17211, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17217, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17432, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16207, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16382, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16389, ⟨#[0, 3, 2, 5, 6, 4, 1], #[0, 6, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16655, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16845, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17211, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17217, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17432, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16845, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17211, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17217, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17432, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17506, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17604, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17609, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17646, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows01696
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01712

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (40395) 33554432, #[(⟨6, 63, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2431, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2558, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2559, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2942, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2943, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3070, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3071, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3966, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03852, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15978, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16004, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16155, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16169, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16352, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16382, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16623, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16655, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16352, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16382, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16623, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16655, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v17172, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17211, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17398, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17432, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16352, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16382, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16623, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16655, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v17172, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17211, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17398, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17432, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17172, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17211, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17398, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17432, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17573, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17604, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17629, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17646, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (113995) 67108864, #[(⟨6, 63, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 251, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2431, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2558, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2559, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2942, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2943, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3070, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3071, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3966, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03851, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15982, ⟨#[0, 2, 1, 4, 5, 6, 3], #[0, 2, 1, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16008, ⟨#[0, 2, 1, 4, 5, 6, 3], #[0, 2, 1, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16155, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16169, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16363, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16389, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16623, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16655, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16363, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v16389, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16623, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16655, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v17178, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17217, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17398, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17432, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16363, ⟨#[0, 4, 1, 5, 6, 3, 2], #[0, 2, 6, 5, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v16389, ⟨#[0, 3, 2, 5, 6, 4, 1], #[0, 6, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16623, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16655, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v17178, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17217, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17398, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17432, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17178, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17217, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17398, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17432, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17578, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17609, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17629, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17646, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (31925) 16777216, #[(⟨6, 63, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3902, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03850, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v16195, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16207, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16352, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16382, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16363, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16389, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16623, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16655, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16820, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16845, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17172, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17211, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17178, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17217, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17398, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17432, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16820, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16845, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17172, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17211, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17178, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17217, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17398, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17432, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17487, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17506, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17573, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17604, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17578, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17609, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17629, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17646, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowDirectOK pattern2 sizeOK2 3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (31925) 16777216, #[(⟨6, 63, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3902, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def row4 : WeightedRow := ⟨mkRat (31925) 16777216, #[(⟨6, 63, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3902, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern5 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-760807) 33554432, #[(⟨4, 15, 2, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 2, #[3, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 191, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 3, 3, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00421, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00956, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01635, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v01635, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02371, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02435, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02944, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02944, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v03479, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-72755) 67108864, #[(⟨4, 15, 2, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 2, #[2, 0, 1, 0]⟩, -1), (⟨5, 59, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00420, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v01258, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v01635, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02164, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02371, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02640, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02944, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v03233, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03479, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowDirectOK pattern6 sizeOK6 1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-72755) 67108864, #[(⟨4, 15, 2, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 2, #[2, 0, 1, 0]⟩, -1), (⟨5, 59, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[2, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1264665) 67108864, #[(⟨4, 15, 2, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 2, #[2, 0, 0, 1]⟩, -1), (⟨5, 185, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 223, 2, 2, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00419, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01842, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02435, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02640, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02944, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02640, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v02944, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v03233, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03479, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1268643) 67108864, #[(⟨5, 31, 2, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 639, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00956, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03858, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04185, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04185, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04673, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04857, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05746, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05746, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v06915, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04889, ⟨#[0, 2, 3, 5, 1, 4], #[0, 4, 1, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v05784, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05784, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v06946, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07361, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07987, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07987, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08202, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (13553) 8388608, #[(⟨5, 31, 2, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00955, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v04029, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04185, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04601, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04673, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05545, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05746, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v06715, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06915, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05622, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05784, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v06746, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06946, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07787, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07987, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08112, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08202, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowDirectOK pattern10 sizeOK10 1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (13553) 8388608, #[(⟨5, 31, 2, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-475291) 67108864, #[(⟨5, 31, 2, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 959, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00954, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04756, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v04857, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05545, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05746, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05545, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05746, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v06715, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06915, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07251, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07361, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07787, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07987, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07787, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07987, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08112, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08202, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1353449) 67108864, #[(⟨5, 31, 2, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 959, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00953, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04821, ⟨#[0, 2, 3, 5, 1, 4], #[0, 4, 1, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v04889, ⟨#[0, 2, 3, 5, 1, 4], #[0, 4, 1, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v05622, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05784, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05622, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v05784, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v06746, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06946, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07251, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07361, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07787, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07987, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07787, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07987, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08112, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08202, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowDirectOK pattern13 sizeOK13 4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨63, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1109961) 33554432, #[(⟨6, 63, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2303, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 2559, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 3071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03858, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15952, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16010, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16010, ⟨#[0, 2, 1, 4, 5, 6, 3], #[0, 2, 1, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16171, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16203, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16384, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16384, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16656, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16209, ⟨#[0, 2, 3, 5, 1, 6, 4], #[0, 4, 1, 2, 6, 3, 5]⟩), (EN.Certificate.SharedKeys.v16390, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16390, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v16661, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16846, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17218, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17218, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17433, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16209, ⟨#[0, 2, 3, 5, 6, 1, 4], #[0, 5, 1, 2, 6, 3, 4]⟩), (EN.Certificate.SharedKeys.v16390, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16390, ⟨#[0, 4, 1, 5, 6, 3, 2], #[0, 2, 6, 5, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v16661, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16846, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17218, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17218, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17433, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16852, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17225, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17225, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17440, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17507, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17610, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17610, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17647, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨63, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (143707) 8388608, #[(⟨6, 63, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 251, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03857, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15984, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16010, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16158, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16171, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16354, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16384, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16624, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16656, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16365, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16390, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16629, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16661, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v17179, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17218, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17399, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17433, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16365, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16390, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16629, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16661, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v17179, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17218, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17399, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17433, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17186, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17225, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17406, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17440, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17579, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17610, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17630, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17647, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows01712
end
