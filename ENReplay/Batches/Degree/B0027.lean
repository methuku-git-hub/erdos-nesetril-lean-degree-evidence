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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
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
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import ENReplay.Keys.P001
public import EN.Certificate.ReplayMin.Minimum2
public import EN.Certificate.ReplayCatalogueKeys.Size5Part000
public import EN.Certificate.ReplayCatalogueKeys.Size6Part002
public import ENReplay.Keys.P000

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows01728

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨63, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (143707) 8388608, #[(⟨6, 63, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 251, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03857, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15984, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16010, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16158, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16171, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16354, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16384, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16624, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16656, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16365, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16390, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16629, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16661, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v17179, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17218, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17399, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17433, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16365, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16390, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16629, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16661, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v17179, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17218, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17399, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17433, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17186, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17225, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17406, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17440, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17579, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17610, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17630, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17647, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨63, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-697983) 33554432, #[(⟨6, 63, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2359, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 2943, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 3070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3902, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03856, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16186, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16203, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16354, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16384, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16354, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16384, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16624, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16656, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16821, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16846, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17179, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17218, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17179, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17218, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17399, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17433, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16821, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16846, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17179, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17218, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17179, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17218, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17399, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17433, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17488, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17507, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17579, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17610, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17579, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17610, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17630, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17647, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨63, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (36847) 16777216, #[(⟨6, 63, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03855, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16196, ⟨#[0, 2, 3, 5, 1, 6, 4], #[0, 4, 1, 2, 6, 3, 5]⟩), (EN.Certificate.SharedKeys.v16209, ⟨#[0, 2, 3, 5, 1, 6, 4], #[0, 4, 1, 2, 6, 3, 5]⟩), (EN.Certificate.SharedKeys.v16365, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16390, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16365, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v16390, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v16629, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16661, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16821, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16846, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17179, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17218, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17179, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17218, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17399, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17433, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16827, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v16852, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17186, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17225, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17186, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17225, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17406, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17440, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17488, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17507, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17579, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17610, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17579, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17610, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17630, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17647, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowDirectOK pattern2 sizeOK2 4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (36847) 16777216, #[(⟨6, 63, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-590693) 67108864, #[(⟨5, 31, 2, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 639, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 767, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 927, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00968, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03863, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04190, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04190, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04677, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04873, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05758, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05758, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v06921, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04873, ⟨#[0, 2, 3, 5, 1, 4], #[0, 4, 1, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v05758, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05758, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v06921, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07366, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07993, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07993, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08207, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (7667) 8388608, #[(⟨5, 31, 2, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00967, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v04035, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04190, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04606, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04677, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05559, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05758, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v06721, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06921, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05559, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05758, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v06721, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06921, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07793, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07993, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08117, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08207, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowDirectOK pattern5 sizeOK5 1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (7667) 8388608, #[(⟨5, 31, 2, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-69241) 33554432, #[(⟨5, 31, 2, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 959, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00966, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04769, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v04873, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05559, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05758, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05559, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05758, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v06721, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06921, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07256, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07366, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07793, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07993, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07793, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07993, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08117, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08207, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowDirectOK pattern7 sizeOK7 3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-69241) 33554432, #[(⟨5, 31, 2, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 959, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨63, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-974387) 33554432, #[(⟨6, 63, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2303, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 2559, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 3071, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3903, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4095, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03863, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15953, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16011, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16011, ⟨#[0, 2, 1, 4, 5, 6, 3], #[0, 2, 1, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16172, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16206, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16386, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16386, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16657, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16206, ⟨#[0, 2, 3, 5, 1, 6, 4], #[0, 4, 1, 2, 6, 3, 5]⟩), (EN.Certificate.SharedKeys.v16386, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16386, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v16657, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16847, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17219, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17219, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17434, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16210, ⟨#[0, 2, 3, 5, 6, 1, 4], #[0, 5, 1, 2, 6, 3, 4]⟩), (EN.Certificate.SharedKeys.v16391, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16391, ⟨#[0, 4, 1, 5, 6, 3, 2], #[0, 2, 6, 5, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v16662, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16848, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17220, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17220, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17435, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16848, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17220, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17220, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17435, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17508, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17611, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17611, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17648, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨63, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (829371) 67108864, #[(⟨6, 63, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 251, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3966, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03862, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15985, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16011, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16159, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16172, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16356, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16386, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16625, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16657, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16356, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16386, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16625, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16657, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v17180, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17219, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17400, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17434, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16366, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16391, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16630, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16662, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v17181, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17220, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17401, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17435, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17181, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17220, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17401, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17435, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17580, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17611, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17631, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17648, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowDirectOK pattern10 sizeOK10 1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (829371) 67108864, #[(⟨6, 63, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 251, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3966, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨63, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (551735) 33554432, #[(⟨6, 63, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2359, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03861, ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16188, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16206, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16356, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16386, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16356, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16386, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16625, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16657, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16822, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16847, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17180, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17219, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17180, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17219, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17400, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17434, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16823, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16848, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17181, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17220, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17181, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17220, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17401, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17435, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17489, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17508, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17580, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17611, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17580, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17611, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17631, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17648, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowDirectOK pattern12 sizeOK12 3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (551735) 33554432, #[(⟨6, 63, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2359, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨63, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1617741) 67108864, #[(⟨6, 63, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 2943, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 3070, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3902, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03860, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16197, ⟨#[0, 2, 3, 5, 6, 1, 4], #[0, 5, 1, 2, 6, 3, 4]⟩), (EN.Certificate.SharedKeys.v16210, ⟨#[0, 2, 3, 5, 6, 1, 4], #[0, 5, 1, 2, 6, 3, 4]⟩), (EN.Certificate.SharedKeys.v16366, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16391, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16366, ⟨#[0, 4, 1, 5, 6, 3, 2], #[0, 2, 6, 5, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v16391, ⟨#[0, 4, 1, 5, 6, 3, 2], #[0, 2, 6, 5, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v16630, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16662, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16823, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16848, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17181, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17220, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17181, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17220, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17401, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17435, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16823, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v16848, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17181, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17220, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17181, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17220, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17401, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17435, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17489, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17508, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17580, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17611, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17580, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17611, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17631, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17648, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowDirectOK pattern14 sizeOK14 5 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (4386139) 67108864, #[(⟨4, 15, 2, 3, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 3, #[3, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 191, 3, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 6, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 3, 7, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00445, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00984, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01656, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v01656, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02387, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02492, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02999, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02999, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v03507, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows01728
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01744

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (1325433) 67108864, #[(⟨4, 15, 2, 3, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 3, #[2, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 3, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 7, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00444, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v01231, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01656, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02180, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02387, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02695, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02999, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v03261, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03507, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowDirectOK pattern0 sizeOK0 1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (1325433) 67108864, #[(⟨4, 15, 2, 3, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 3, #[2, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 3, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 7, #[2, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (230937) 16777216, #[(⟨4, 15, 2, 3, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 3, #[2, 0, 0, 1]⟩, -1), (⟨5, 185, 0, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 223, 2, 6, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 3, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 7, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00443, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01895, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02492, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02695, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02999, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02695, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v02999, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v03261, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03507, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1242555) 67108864, #[(⟨5, 31, 2, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 639, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00984, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03868, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04197, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04197, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04683, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04885, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05772, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05772, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v06940, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04894, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05796, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05796, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v06965, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07384, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08021, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08021, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08222, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (63651) 33554432, #[(⟨5, 31, 2, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00983, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v04042, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04197, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04612, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04683, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05573, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05772, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v06740, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06940, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05636, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05796, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v06765, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06965, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07821, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08021, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08132, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08222, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowDirectOK pattern4 sizeOK4 1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (63651) 33554432, #[(⟨5, 31, 2, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1384875) 67108864, #[(⟨5, 31, 2, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 959, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00982, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04781, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v04885, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05573, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05772, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05573, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05772, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v06740, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06940, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07274, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07384, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07821, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08021, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07821, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08021, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08132, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08222, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-164203) 33554432, #[(⟨5, 31, 2, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 959, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00981, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04833, ⟨#[0, 2, 3, 5, 1, 4], #[0, 4, 1, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v04894, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05636, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05796, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05636, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v05796, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v06765, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06965, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07274, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07384, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07821, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08021, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07821, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08021, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08132, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08222, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowDirectOK pattern7 sizeOK7 4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨63, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-533449) 67108864, #[(⟨6, 63, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2303, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 2559, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 3071, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4095, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03868, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15954, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16012, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16012, ⟨#[0, 2, 1, 4, 5, 6, 3], #[0, 2, 1, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16173, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16208, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16388, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16388, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16660, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16211, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16393, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16393, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v16665, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16851, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17224, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17224, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17439, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16211, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16393, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16393, ⟨#[0, 4, 1, 5, 6, 3, 2], #[0, 2, 6, 5, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v16665, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16851, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17224, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17224, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17439, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16854, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17228, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17228, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17443, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17511, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17615, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17615, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17651, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨63, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (11681) 67108864, #[(⟨6, 63, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 251, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03867, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15986, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16012, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16160, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16173, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16358, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16388, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16628, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16660, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16368, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16393, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16633, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16665, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v17185, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17224, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17405, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17439, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16368, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16393, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16633, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16665, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v17185, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17224, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17405, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17439, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17189, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17228, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17409, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17443, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17584, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17615, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17634, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17651, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowDirectOK pattern9 sizeOK9 1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (11681) 67108864, #[(⟨6, 63, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 251, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨63, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (129071) 67108864, #[(⟨6, 63, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2359, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 2943, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 3070, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3902, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3967, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03866, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16190, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16208, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16358, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16388, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16358, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16388, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16628, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16660, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16826, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16851, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17185, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17224, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17185, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17224, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17405, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17439, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16826, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16851, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17185, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17224, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17185, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17224, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17405, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17439, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17492, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17511, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17584, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17615, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17584, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17615, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17634, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17651, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨63, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (81887) 16777216, #[(⟨6, 63, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3967, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03865, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16199, ⟨#[0, 2, 3, 5, 1, 6, 4], #[0, 4, 1, 2, 6, 3, 5]⟩), (EN.Certificate.SharedKeys.v16211, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16368, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16393, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16368, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v16393, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v16633, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16665, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16826, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16851, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17185, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17224, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17185, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17224, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17405, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17439, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16829, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v16854, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17189, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17228, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17189, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17228, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17409, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17443, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17492, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17511, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17584, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17615, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17584, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17615, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17634, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17651, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowDirectOK pattern12 sizeOK12 4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (81887) 16777216, #[(⟨6, 63, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3967, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 0, 3]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-312827) 8388608, #[(⟨3, 7, 0, 0, #[0, 0, 3]⟩, 1), (⟨3, 7, 0, 0, #[0, 0, 4]⟩, -1), (⟨4, 15, 3, 3, #[3, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 3, 0, 0]⟩, -2), (⟨4, 63, 0, 0, #[0, 0, 0, 3]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00073, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00469, ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩), (EN.Certificate.SharedKeys.v00594, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v00594, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩), (EN.Certificate.SharedKeys.v00680, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩)]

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
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 0, 3]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (136151) 67108864, #[(⟨3, 7, 0, 0, #[0, 0, 3]⟩, 1), (⟨3, 7, 0, 0, #[0, 1, 3]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 3, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 3, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 0, 0, 3]⟩, -1), (⟨4, 63, 0, 0, #[0, 0, 0, 3]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00077, ⟨#[1, 0, 2], #[1, 0, 2]⟩), (EN.Certificate.SharedKeys.v00278, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00527, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00594, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v00680, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows01744
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01760

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 0, 3]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (136151) 67108864, #[(⟨3, 7, 0, 0, #[0, 0, 3]⟩, 1), (⟨3, 7, 0, 0, #[0, 1, 3]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 3, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 3, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 0, 0, 3]⟩, -1), (⟨4, 63, 0, 0, #[0, 0, 0, 3]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00077, ⟨#[1, 0, 2], #[1, 0, 2]⟩), (EN.Certificate.SharedKeys.v00278, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00527, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00594, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v00680, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩)]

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
  replayPatternAt 2 ⟨15, (1, 2), (1, 2), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-75691) 16777216, #[(⟨4, 15, 3, 3, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 3, 3, #[3, 0, 0, 0]⟩, -1), (⟨5, 31, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 191, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 6, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 7, 7, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00469, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00996, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01677, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v01677, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02403, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02504, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03075, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v03075, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v03518, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (1, 2), (1, 2), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (63101) 33554432, #[(⟨4, 15, 3, 3, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 3, 3, #[2, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00468, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v01176, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01677, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02217, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02403, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02731, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03075, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v03272, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03518, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowDirectOK pattern2 sizeOK2 1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (63101) 33554432, #[(⟨4, 15, 3, 3, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 3, 3, #[2, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 2, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  replayPatternAt 2 ⟨15, (1, 2), (1, 2), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-296561) 16777216, #[(⟨4, 15, 3, 3, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 3, 3, #[2, 0, 0, 1]⟩, -1), (⟨5, 185, 7, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 207, 6, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 2, 0, 0, 0]⟩, -2), (⟨5, 223, 6, 6, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 7, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00467, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v02022, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02504, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02731, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03075, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02731, ⟨#[1, 4, 0, 2, 3], #[2, 0, 3, 4, 1]⟩), (EN.Certificate.SharedKeys.v03075, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v03272, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03518, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨31, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1117553) 33554432, #[(⟨5, 31, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 639, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 767, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 927, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00996, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03872, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04203, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04203, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04688, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04899, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05815, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05815, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v07010, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04899, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05815, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05815, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v07010, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07406, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08066, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08066, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08226, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (7447) 33554432, #[(⟨5, 31, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00995, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v04055, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04203, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04624, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04688, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05671, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05815, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v06810, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07010, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05671, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05815, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v06810, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07010, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07866, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08066, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08136, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08226, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowDirectOK pattern6 sizeOK6 1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (7447) 33554432, #[(⟨5, 31, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨31, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-167589) 67108864, #[(⟨5, 31, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 959, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00994, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04851, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v04899, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05671, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05815, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05671, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05815, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v06810, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07010, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07296, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07406, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07866, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08066, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07866, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08066, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08136, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08226, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowDirectOK pattern8 sizeOK8 3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-167589) 67108864, #[(⟨5, 31, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 959, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-745275) 67108864, #[(⟨6, 63, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2303, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2431, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 2559, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2879, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2943, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 3071, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3903, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4095, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03872, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15955, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16013, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16013, ⟨#[0, 2, 1, 4, 5, 6, 3], #[0, 2, 1, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16174, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16212, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16396, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16396, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16672, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16212, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16396, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16396, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v16672, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16858, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17235, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17235, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17451, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16212, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16396, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16396, ⟨#[0, 4, 1, 5, 6, 3, 2], #[0, 2, 6, 5, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v16672, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16858, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17235, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17235, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17451, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16858, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17235, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17235, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17451, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17515, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17622, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17622, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17652, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-8889) 16777216, #[(⟨6, 63, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 251, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2431, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2558, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2559, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2942, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2943, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3070, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3071, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3966, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03871, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15988, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16013, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16162, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16174, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16373, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16396, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16640, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16672, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16373, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16396, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16640, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16672, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v17196, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17235, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17417, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17451, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16373, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16396, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16640, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16672, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v17196, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17235, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17417, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17451, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17196, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17235, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17417, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17451, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17591, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17622, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17635, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17652, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowDirectOK pattern11 sizeOK11 1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-8889) 16777216, #[(⟨6, 63, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 251, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2431, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2558, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2559, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2942, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2943, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3070, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3071, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3966, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-4669) 8388608, #[(⟨6, 63, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 2943, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 3070, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3902, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3967, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03870, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v16202, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16212, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16373, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16396, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16373, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16396, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16640, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16672, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16833, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16858, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17196, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17235, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17196, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17235, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17417, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17451, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16833, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16858, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17196, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17235, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17196, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17235, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17417, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17451, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17496, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17515, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17591, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17622, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17591, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17622, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17635, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17652, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowDirectOK pattern13 sizeOK13 3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-4669) 8388608, #[(⟨6, 63, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 2943, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 3070, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3902, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3967, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def row15 : WeightedRow := ⟨mkRat (-4669) 8388608, #[(⟨6, 63, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 2943, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 3070, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3902, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3967, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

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

end EN.Certificate.ReplayDegreeRows.Rows01760
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01776

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 0 ⟨1, (0, 1), (0, 1), #[2, 2]⟩
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-4495969) 67108864, #[(⟨2, 1, 0, 0, #[2, 2]⟩, 1), (⟨2, 1, 0, 0, #[2, 3]⟩, -1), (⟨3, 3, 0, 0, #[2, 2, 0]⟩, -1), (⟨3, 7, 0, 0, #[2, 2, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00011, ⟨#[1, 0], #[1, 0]⟩), (EN.Certificate.SharedKeys.v00042, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00090, ⟨#[0, 1, 2], #[0, 1, 2]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowDirectOK pattern0 sizeOK0 0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-4495969) 67108864, #[(⟨2, 1, 0, 0, #[2, 2]⟩, 1), (⟨2, 1, 0, 0, #[2, 3]⟩, -1), (⟨3, 3, 0, 0, #[2, 2, 0]⟩, -1), (⟨3, 7, 0, 0, #[2, 2, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[1, 2, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (1436641) 16777216, #[(⟨3, 3, 0, 0, #[1, 2, 0]⟩, 1), (⟨3, 3, 0, 0, #[1, 3, 0]⟩, -1), (⟨4, 13, 0, 0, #[1, 2, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 2, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[1, 0, 2, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00036, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00179, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00298, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00488, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (EN.Certificate.SharedKeys.v00600, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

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
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[1, 2, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (1001271) 67108864, #[(⟨3, 3, 0, 0, #[1, 2, 0]⟩, 1), (⟨3, 3, 0, 0, #[2, 2, 0]⟩, -1), (⟨4, 7, 0, 0, #[1, 2, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 2, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[1, 0, 0, 2]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00042, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00132, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00298, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00413, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v00600, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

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
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[1, 2, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-11261011) 67108864, #[(⟨3, 3, 0, 0, #[1, 2, 0]⟩, 1), (⟨3, 3, 0, 0, #[1, 2, 1]⟩, -1), (⟨4, 13, 2, 2, #[1, 0, 0, 2]⟩, -1), (⟨4, 30, 1, 1, #[1, 0, 2, 0]⟩, -1), (⟨4, 15, 2, 2, #[1, 0, 0, 2]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00035, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00237, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v00413, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v00488, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (EN.Certificate.SharedKeys.v00600, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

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
  replayPatternAt 2 ⟨7, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-2034417) 33554432, #[(⟨4, 7, 0, 0, #[0, 2, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[0, 3, 0, 0]⟩, -1), (⟨5, 29, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 2, 0, 0]⟩, -2), (⟨5, 63, 1, 1, #[0, 0, 2, 0, 0]⟩, -2), (⟨5, 126, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00125, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00759, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v00886, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01281, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01529, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01281, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v01529, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v01700, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01781, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨7, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-363203) 8388608, #[(⟨4, 7, 0, 0, #[0, 2, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[1, 2, 0, 0]⟩, -1), (⟨5, 15, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 0, 2, 0]⟩, -2), (⟨5, 63, 1, 1, #[0, 0, 2, 0, 0]⟩, -2), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00132, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00732, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v00886, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v00946, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v01529, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00946, ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩), (EN.Certificate.SharedKeys.v01529, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v01622, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v01781, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨7, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (122233) 8388608, #[(⟨4, 7, 0, 0, #[0, 2, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[0, 2, 0, 1]⟩, -1), (⟨5, 29, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00124, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00807, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v00946, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v01281, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01529, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01374, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v01622, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v01700, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01781, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowDirectOK pattern7 sizeOK7 2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (122233) 8388608, #[(⟨4, 7, 0, 0, #[0, 2, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[0, 2, 0, 1]⟩, -1), (⟨5, 29, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 2, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-3362991) 67108864, #[(⟨4, 13, 0, 0, #[1, 1, 0, 0]⟩, 1), (⟨4, 13, 0, 0, #[1, 2, 0, 0]⟩, -1), (⟨5, 29, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 185, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00179, ⟨#[1, 0, 3, 2], #[1, 0, 3, 2]⟩), (EN.Certificate.SharedKeys.v00763, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01119, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01290, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02047, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01846, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02047, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02637, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v03029, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-3362991) 67108864, #[(⟨4, 13, 0, 0, #[1, 1, 0, 0]⟩, 1), (⟨4, 13, 0, 0, #[1, 2, 0, 0]⟩, -1), (⟨5, 29, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 62, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00179, ⟨#[1, 0, 3, 2], #[1, 0, 3, 2]⟩), (EN.Certificate.SharedKeys.v00763, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01119, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01290, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02047, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01846, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02047, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02637, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v03029, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-938783) 33554432, #[(⟨4, 13, 0, 0, #[1, 1, 0, 0]⟩, 1), (⟨4, 13, 0, 0, #[1, 1, 0, 1]⟩, -1), (⟨5, 58, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 185, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 1, 0]⟩, -2), (⟨5, 223, 4, 4, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00178, ⟨#[1, 0, 3, 2], #[1, 0, 3, 2]⟩), (EN.Certificate.SharedKeys.v01015, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v01290, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v01846, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02047, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v02525, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v02637, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v02637, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (EN.Certificate.SharedKeys.v03029, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-938783) 33554432, #[(⟨4, 13, 0, 0, #[1, 1, 0, 0]⟩, 1), (⟨4, 13, 0, 0, #[1, 1, 0, 1]⟩, -1), (⟨5, 58, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 185, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 1, 0]⟩, -2), (⟨5, 223, 4, 4, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00178, ⟨#[1, 0, 3, 2], #[1, 0, 3, 2]⟩), (EN.Certificate.SharedKeys.v01015, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v01290, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v01846, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02047, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v02525, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v02637, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v02637, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (EN.Certificate.SharedKeys.v03029, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨29, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (616447) 33554432, #[(⟨5, 29, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 121, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 695, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 954, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 763, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 958, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00759, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03875, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v03971, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04495, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04564, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04993, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05218, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v06211, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06463, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04993, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05218, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v06211, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06463, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07410, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07500, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07825, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08025, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1616183) 33554432, #[(⟨5, 29, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 61, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 695, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 923, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 763, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 957, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00763, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03798, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v03971, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04071, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04564, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04755, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05218, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05542, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06463, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04755, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05218, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05542, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06463, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07132, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07500, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07650, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08025, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-375307) 16777216, #[(⟨5, 29, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 659, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00757, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04699, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v04755, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v04993, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05218, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05412, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v05542, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06211, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06463, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07014, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07132, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07410, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07500, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07566, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07650, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07825, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08025, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows01776
end
