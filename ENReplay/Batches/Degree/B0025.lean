module
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplaySevenTargets
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part000
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import EN.Certificate.ReplayMin.Minimum2
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import ENReplay.Keys.P000
public import ENReplay.Keys.P001
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P007
public import ENReplay.Keys.P012
public import ENReplay.Keys.P016

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows01600

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (4713005) 67108864, #[(⟨4, 7, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨5, 29, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00153, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v00780, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v00919, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01304, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01552, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01324, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v01572, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v01721, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01802, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (1621405) 67108864, #[(⟨4, 7, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 1, #[1, 0, 0, 1]⟩, -1), (⟨5, 29, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 63, 1, 3, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 126, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00151, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00834, ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩), (EN.Certificate.SharedKeys.v00965, ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩), (EN.Certificate.SharedKeys.v01324, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v01572, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v01324, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v01572, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v01721, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01802, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (620849) 33554432, #[(⟨5, 15, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 15, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 31, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 63, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 127, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 127, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 63, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00746, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03792, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v03844, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03844, ⟨#[0, 3, 1, 4, 5, 2], #[0, 2, 5, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v04157, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03860, ⟨#[0, 3, 4, 1, 5, 2], #[0, 3, 5, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v04162, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v04162, ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v04401, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03862, ⟨#[0, 3, 4, 5, 2, 1], #[0, 5, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v04164, ⟨#[0, 2, 4, 5, 3, 1], #[0, 5, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v04164, ⟨#[0, 4, 2, 5, 3, 1], #[0, 5, 2, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v04402, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04188, ⟨#[0, 4, 5, 2, 3, 1], #[0, 5, 3, 4, 1, 2]⟩), (EN.Certificate.SharedKeys.v04408, ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v04408, ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩), (EN.Certificate.SharedKeys.v04480, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-554303) 67108864, #[(⟨5, 15, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 15, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 61, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 127, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 254, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 126, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 254, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00739, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03821, ⟨#[0, 3, 4, 5, 1, 2], #[0, 4, 5, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03862, ⟨#[0, 3, 4, 5, 2, 1], #[0, 5, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v04082, ⟨#[0, 2, 4, 5, 3, 1], #[0, 5, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v04164, ⟨#[0, 2, 4, 5, 3, 1], #[0, 5, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v04082, ⟨#[0, 4, 2, 5, 3, 1], #[0, 5, 2, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v04164, ⟨#[0, 4, 2, 5, 3, 1], #[0, 5, 2, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v04326, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04402, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04106, ⟨#[0, 4, 5, 2, 3, 1], #[0, 5, 3, 4, 1, 2]⟩), (EN.Certificate.SharedKeys.v04188, ⟨#[0, 4, 5, 2, 3, 1], #[0, 5, 3, 4, 1, 2]⟩), (EN.Certificate.SharedKeys.v04332, ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v04408, ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v04332, ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩), (EN.Certificate.SharedKeys.v04408, ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩), (EN.Certificate.SharedKeys.v04454, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04480, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-250607) 67108864, #[(⟨5, 15, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 15, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 61, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 63, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 126, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 254, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 254, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00742, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v03801, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03844, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04075, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04157, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04080, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v04162, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v04325, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04401, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04082, ⟨#[0, 2, 4, 5, 3, 1], #[0, 5, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v04164, ⟨#[0, 2, 4, 5, 3, 1], #[0, 5, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v04326, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04402, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04332, ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v04408, ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v04454, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04480, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-250607) 67108864, #[(⟨5, 15, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 15, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 61, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 63, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 126, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 254, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 254, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00742, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v03801, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03844, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04075, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04157, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04080, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v04162, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v04325, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04401, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04082, ⟨#[0, 2, 4, 5, 3, 1], #[0, 5, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v04164, ⟨#[0, 2, 4, 5, 3, 1], #[0, 5, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v04326, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04402, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04332, ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v04408, ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v04454, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04480, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-190289) 33554432, #[(⟨5, 15, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 15, 0, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 61, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 63, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 126, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 254, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00740, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03818, ⟨#[0, 3, 4, 1, 5, 2], #[0, 3, 5, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v03860, ⟨#[0, 3, 4, 1, 5, 2], #[0, 3, 5, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v04080, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v04162, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v04080, ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v04162, ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v04325, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04401, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04106, ⟨#[0, 4, 5, 2, 3, 1], #[0, 5, 3, 4, 1, 2]⟩), (EN.Certificate.SharedKeys.v04188, ⟨#[0, 4, 5, 2, 3, 1], #[0, 5, 3, 4, 1, 2]⟩), (EN.Certificate.SharedKeys.v04332, ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v04408, ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v04332, ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩), (EN.Certificate.SharedKeys.v04408, ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩), (EN.Certificate.SharedKeys.v04454, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04480, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 4 ⟨61, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (93505490754946958708315791066522253) 6928187166872959493434445777785061376, #[(⟨6, 61, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 125, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2423, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2429, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2555, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2875, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2939, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3899, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03822, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15945, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v15985, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15997, ⟨#[0, 2, 1, 4, 5, 6, 3], #[0, 2, 1, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16159, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16193, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16318, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16361, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16595, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16193, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16318, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16361, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16595, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16803, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17094, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17149, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17368, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16197, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16323, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16366, ⟨#[0, 3, 2, 5, 6, 4, 1], #[0, 6, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16601, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16804, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17095, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17150, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17369, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16804, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17095, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17150, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17369, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17475, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17537, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17563, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17620, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨61, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1171310688386536190373829805) 316912650057057350374175801344, #[(⟨6, 61, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 249, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2297, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2423, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2554, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2555, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2938, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2939, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3066, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3962, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03821, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15960, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15985, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16145, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16159, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16267, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16318, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16558, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16595, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16267, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16318, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16558, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16595, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v17063, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17094, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17329, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17368, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16272, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16323, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16564, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16601, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v17064, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17095, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17330, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17369, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17064, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17095, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17330, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17369, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17522, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17537, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17589, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17620, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨61, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-222240120066981408667591384489185505) 6928187166872959493434445777785061376, #[(⟨6, 61, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 250, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2297, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2429, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2554, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2555, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2940, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3066, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3964, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03820, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15969, ⟨#[0, 2, 1, 4, 5, 6, 3], #[0, 2, 1, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15997, ⟨#[0, 2, 1, 4, 5, 6, 3], #[0, 2, 1, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16145, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16159, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16335, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16361, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16558, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16595, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16335, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v16361, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16558, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16595, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v17118, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17149, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17329, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17368, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16340, ⟨#[0, 4, 1, 5, 6, 3, 2], #[0, 2, 6, 5, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v16366, ⟨#[0, 3, 2, 5, 6, 4, 1], #[0, 6, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16564, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16601, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v17119, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17150, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17330, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17369, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17119, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17150, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17330, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17369, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17548, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17563, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17589, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17620, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨61, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-374915) 33554432, #[(⟨6, 61, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2355, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03819, ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16178, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16193, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16267, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16318, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16335, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16361, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16558, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16595, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16779, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16803, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17063, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17094, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17118, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17149, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17329, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17368, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16780, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16804, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17064, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17095, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17119, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17150, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17330, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17369, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17457, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17475, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17522, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17537, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17548, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17563, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17589, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17620, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowDirectOK pattern10 sizeOK10 3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨61, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-374915) 33554432, #[(⟨6, 61, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2355, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03819, ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16178, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16193, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16267, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16318, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16335, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16361, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16558, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16595, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16779, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16803, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17063, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17094, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17118, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17149, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17329, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17368, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16780, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16804, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17064, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17095, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17119, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17150, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17330, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17369, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17457, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17475, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17522, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17537, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17548, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17563, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17589, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17620, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨61, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-977787) 67108864, #[(⟨6, 61, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2355, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2875, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2938, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2939, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2940, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3066, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3898, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03818, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16182, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16197, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16272, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16323, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16340, ⟨#[0, 4, 1, 5, 6, 3, 2], #[0, 2, 6, 5, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v16366, ⟨#[0, 3, 2, 5, 6, 4, 1], #[0, 6, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16564, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16601, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16780, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16804, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17064, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17095, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17119, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17150, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17330, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17369, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16780, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v16804, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17064, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17095, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17119, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17150, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17330, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17369, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17457, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17475, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17522, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17537, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17548, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17563, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17589, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17620, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowDirectOK pattern12 sizeOK12 5 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (1, 2), #[0, 2, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (4309793) 67108864, #[(⟨4, 13, 2, 3, #[0, 2, 0, 0]⟩, 1), (⟨4, 13, 2, 3, #[0, 3, 0, 0]⟩, -1), (⟨5, 29, 2, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00265, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00859, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v01270, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01931, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02195, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01408, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (EN.Certificate.SharedKeys.v02201, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02771, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (EN.Certificate.SharedKeys.v03083, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 3), (1, 2), #[0, 2, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (2907681) 33554432, #[(⟨4, 13, 2, 3, #[0, 2, 0, 0]⟩, 1), (⟨4, 13, 2, 3, #[1, 2, 0, 0]⟩, -1), (⟨5, 29, 2, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00268, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00853, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01270, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01397, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02195, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01937, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02201, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02756, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v03083, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 3), (1, 2), #[0, 2, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (7164691) 67108864, #[(⟨4, 13, 2, 3, #[0, 2, 0, 0]⟩, 1), (⟨4, 13, 2, 3, #[0, 2, 0, 1]⟩, -1), (⟨5, 58, 1, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 3, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00263, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01066, ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩), (EN.Certificate.SharedKeys.v01937, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v01408, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (EN.Certificate.SharedKeys.v02201, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02544, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v02756, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v02771, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (EN.Certificate.SharedKeys.v03083, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows01600
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01616

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (1, 2), #[0, 2, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (3332223) 67108864, #[(⟨4, 13, 2, 3, #[0, 2, 0, 0]⟩, 1), (⟨4, 13, 2, 3, #[0, 2, 1, 0]⟩, -1), (⟨5, 58, 1, 5, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 185, 3, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 3, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00264, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01061, ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v01397, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v01931, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02195, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v02544, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v02756, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v02771, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (EN.Certificate.SharedKeys.v03083, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨29, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-119971) 33554432, #[(⟨5, 29, 2, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 61, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00859, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03828, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04049, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04115, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04619, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04808, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05331, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05615, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06549, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04827, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05359, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05643, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06584, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07188, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07558, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07706, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08059, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-5450481) 67108864, #[(⟨5, 29, 2, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 121, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00858, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03896, ⟨#[1, 0, 4, 2, 3, 5], #[1, 0, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v04049, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04531, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04619, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05036, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05331, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v06297, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06549, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05054, ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩), (EN.Certificate.SharedKeys.v05359, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v06332, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06584, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07468, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07558, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07859, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08059, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (1081443) 33554432, #[(⟨5, 29, 2, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 122, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00857, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03941, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04115, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04531, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04619, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05441, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05615, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06297, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06549, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05465, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v05643, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06332, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06584, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07622, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07706, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07859, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08059, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-178525) 33554432, #[(⟨5, 29, 2, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 659, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00856, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04726, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v04808, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05036, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05331, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05441, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05615, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06297, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06549, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07070, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07188, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07468, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07558, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07622, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07706, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07859, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08059, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1715413) 33554432, #[(⟨5, 29, 2, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 659, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00855, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04738, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v04827, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05054, ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩), (EN.Certificate.SharedKeys.v05359, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05465, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v05643, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06332, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06584, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07070, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07188, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07468, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07558, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07622, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07706, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07859, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08059, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 4 ⟨61, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-24516214182059781514113482111) 633825300114114700748351602688, #[(⟨6, 61, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 125, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2423, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2429, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2555, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2875, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2939, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2875, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03828, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15946, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v15987, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15998, ⟨#[0, 2, 1, 4, 5, 6, 3], #[0, 2, 1, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16161, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16194, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16320, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16364, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16599, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16198, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16325, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16369, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16605, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16807, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17099, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17154, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17374, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16198, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16325, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16369, ⟨#[0, 3, 2, 5, 6, 4, 1], #[0, 6, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16605, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16807, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17099, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17154, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17374, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16810, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17103, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17158, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17379, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17478, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17540, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17566, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17621, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨61, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (2485889) 67108864, #[(⟨6, 61, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 249, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2297, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2423, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2554, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2555, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2938, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2939, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3066, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2938, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03827, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15961, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15987, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16146, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16161, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16269, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16320, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16562, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16599, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16274, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16325, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16568, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16605, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v17068, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17099, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17335, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17374, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16274, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16325, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16568, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16605, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v17068, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17099, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17335, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17374, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17072, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17103, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17340, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17379, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17525, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17540, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17590, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17621, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨61, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (180312582142390221473058104145757) 5111167220120220946834707324076032, #[(⟨6, 61, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 250, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2297, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2429, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2554, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2555, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2940, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3066, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2940, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03826, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15970, ⟨#[0, 2, 1, 4, 5, 6, 3], #[0, 2, 1, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15998, ⟨#[0, 2, 1, 4, 5, 6, 3], #[0, 2, 1, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16146, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16161, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16337, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16364, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16562, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16599, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16342, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v16369, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16568, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16605, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v17123, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17154, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17335, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17374, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16342, ⟨#[0, 4, 1, 5, 6, 3, 2], #[0, 2, 6, 5, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v16369, ⟨#[0, 3, 2, 5, 6, 4, 1], #[0, 6, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16568, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16605, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v17123, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17154, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17335, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17374, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17127, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17158, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17340, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17379, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17551, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17566, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17590, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17621, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨61, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (636784224427366794220236288585653) 15333501660360662840504121972228096, #[(⟨6, 61, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2355, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2875, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2938, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2939, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2940, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3066, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3898, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03825, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16180, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16194, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16269, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16320, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16337, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16364, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16562, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16599, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16783, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16807, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17068, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17099, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17123, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17154, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17335, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17374, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16783, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16807, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17068, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17099, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17123, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17154, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17335, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17374, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17460, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17478, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17525, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17540, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17551, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17566, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17590, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17621, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨61, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (6129249) 67108864, #[(⟨6, 61, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2355, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03824, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16183, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16198, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16274, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16325, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16342, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v16369, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16568, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16605, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16783, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16807, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17068, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17099, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17123, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17154, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17335, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17374, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16786, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v16810, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17072, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17103, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17127, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17158, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17340, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17379, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17460, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17478, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17525, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17540, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17551, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17566, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17590, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17621, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨61, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (6129249) 67108864, #[(⟨6, 61, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2355, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03824, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16183, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16198, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16274, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16325, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16342, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v16369, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16568, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16605, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16783, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16807, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17068, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17099, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17123, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17154, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17335, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17374, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16786, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v16810, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17072, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17103, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17127, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17158, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17340, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17379, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17460, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17478, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17525, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17540, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17551, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17566, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17590, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17621, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 0 ⟨1, (0, 1), (0, 1), #[0, 1]⟩
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-12503719) 67108864, #[(⟨2, 1, 0, 0, #[0, 1]⟩, 1), (⟨2, 1, 0, 0, #[0, 2]⟩, -1), (⟨3, 3, 0, 0, #[1, 0, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00002, ⟨#[0, 1], #[0, 1]⟩), (EN.Certificate.SharedKeys.v00027, ⟨#[1, 0, 2], #[1, 0, 2]⟩), (EN.Certificate.SharedKeys.v00074, ⟨#[0, 1, 2], #[0, 1, 2]⟩)]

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
  replayPatternAt 0 ⟨1, (0, 1), (0, 1), #[0, 1]⟩
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1160419) 8388608, #[(⟨2, 1, 0, 0, #[0, 1]⟩, 1), (⟨2, 1, 0, 0, #[1, 1]⟩, -1), (⟨3, 3, 0, 0, #[0, 1, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00006, ⟨#[0, 1], #[0, 1]⟩), (EN.Certificate.SharedKeys.v00017, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00074, ⟨#[0, 1, 2], #[0, 1, 2]⟩)]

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
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 0, 3]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1709809) 67108864, #[(⟨3, 3, 0, 0, #[0, 0, 3]⟩, 1), (⟨3, 3, 0, 0, #[0, 0, 4]⟩, -1), (⟨4, 13, 2, 2, #[0, 3, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 3, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 0, 3]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 0, 3]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00016, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00234, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v00407, ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩), (EN.Certificate.SharedKeys.v00473, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (EN.Certificate.SharedKeys.v00578, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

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
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 0, 3]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1474341) 67108864, #[(⟨3, 3, 0, 0, #[0, 0, 3]⟩, 1), (⟨3, 3, 0, 0, #[1, 0, 3]⟩, -1), (⟨4, 7, 0, 0, #[0, 0, 0, 3]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 3, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 0, 3]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 0, 3]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00030, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00116, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00272, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00407, ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩), (EN.Certificate.SharedKeys.v00578, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows01616
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01632

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 0, 3]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-403789) 67108864, #[(⟨3, 3, 0, 0, #[0, 0, 3]⟩, 1), (⟨3, 3, 0, 0, #[0, 1, 3]⟩, -1), (⟨4, 13, 0, 0, #[0, 0, 0, 3]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 0, 3]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 0, 3]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 0, 3]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00020, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00164, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00272, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00473, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (EN.Certificate.SharedKeys.v00578, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[0, 2, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-334375) 33554432, #[(⟨4, 13, 2, 2, #[0, 2, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[0, 3, 0, 0]⟩, -1), (⟨5, 29, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00234, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00875, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v01252, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01911, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02158, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01429, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (EN.Certificate.SharedKeys.v02259, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02783, ⟨#[2, 1, 4, 3, 0], #[4, 1, 0, 3, 2]⟩), (EN.Certificate.SharedKeys.v03064, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[0, 2, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (10491) 8388608, #[(⟨4, 13, 2, 2, #[0, 2, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[1, 2, 0, 0]⟩, -1), (⟨5, 29, 2, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 185, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00244, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00816, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01252, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01377, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v02158, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01974, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02259, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02722, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v03064, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[0, 2, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (1336191) 67108864, #[(⟨4, 13, 2, 2, #[0, 2, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[0, 2, 0, 1]⟩, -1), (⟨5, 58, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 7, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00232, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01011, ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩), (EN.Certificate.SharedKeys.v01974, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v01429, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (EN.Certificate.SharedKeys.v02259, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02515, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v02722, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v02783, ⟨#[2, 1, 4, 3, 0], #[4, 1, 0, 3, 2]⟩), (EN.Certificate.SharedKeys.v03064, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[0, 2, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-2115547) 67108864, #[(⟨4, 13, 2, 2, #[0, 2, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[0, 2, 1, 0]⟩, -1), (⟨5, 58, 3, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 185, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 7, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00233, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01082, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v01377, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v01911, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02158, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v02515, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v02722, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v02783, ⟨#[2, 1, 4, 3, 0], #[4, 1, 0, 3, 2]⟩), (EN.Certificate.SharedKeys.v03064, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨29, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-506655) 16777216, #[(⟨5, 29, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 61, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 695, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 701, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 763, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 923, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00875, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03833, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04067, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04121, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04636, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04839, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05394, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05685, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06654, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04839, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05394, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05685, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06654, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07214, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07563, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07710, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08065, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (220185) 16777216, #[(⟨5, 29, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 4, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 121, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 695, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 762, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 763, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 954, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00874, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03886, ⟨#[1, 0, 4, 2, 3, 5], #[1, 0, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v04067, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04543, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04636, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05049, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v05394, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v06402, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06654, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05049, ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩), (EN.Certificate.SharedKeys.v05394, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v06402, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06654, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07473, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07563, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07865, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08065, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-452753) 33554432, #[(⟨5, 29, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 122, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 701, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 762, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 763, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 956, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00873, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03954, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04121, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04543, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04636, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05484, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05685, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06402, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06654, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05484, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v05685, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06402, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06654, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07626, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07710, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07865, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08065, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (1348557) 67108864, #[(⟨5, 29, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 659, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00872, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04745, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v04839, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05049, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v05394, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05484, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05685, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06402, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06654, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07096, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07214, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07473, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07563, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07626, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07710, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07865, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08065, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (1348557) 67108864, #[(⟨5, 29, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 659, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00872, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04745, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v04839, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05049, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v05394, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05484, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05685, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06402, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06654, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07096, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07214, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07473, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07563, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07626, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07710, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07865, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08065, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 4 ⟨61, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-412841600573688508784578620499) 10141204801825835211973625643008, #[(⟨6, 61, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 125, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2423, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2429, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2555, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2875, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2939, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2941, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3067, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3899, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03833, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15947, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v15990, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15999, ⟨#[0, 2, 1, 4, 5, 6, 3], #[0, 2, 1, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16164, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16200, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16330, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16375, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16615, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16200, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16330, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16375, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16615, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16814, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17110, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17165, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17390, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16200, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16330, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16375, ⟨#[0, 3, 2, 5, 6, 4, 1], #[0, 6, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16615, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16814, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17110, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17165, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17390, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16814, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17110, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17165, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17390, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17482, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17541, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17567, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17622, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨61, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (472571040316135439973380099561884199) 24288266630011289939358529204009304064, #[(⟨6, 61, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 249, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2297, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2423, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2554, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2555, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2938, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2939, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3066, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3067, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3962, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03832, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15962, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15990, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16148, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16164, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16279, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16330, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16578, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16615, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16279, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16330, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16578, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16615, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v17079, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17110, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17351, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17390, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16279, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16330, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16578, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16615, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v17079, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17110, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17351, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17390, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17079, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17110, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17351, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17390, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17526, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17541, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17591, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17622, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨61, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (6603983198876093388794422973) 2535301200456458802993406410752, #[(⟨6, 61, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 250, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2297, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2429, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2554, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2555, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2940, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2941, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3066, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3067, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3964, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03831, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15972, ⟨#[0, 2, 1, 4, 5, 6, 3], #[0, 2, 1, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15999, ⟨#[0, 2, 1, 4, 5, 6, 3], #[0, 2, 1, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16148, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16164, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16345, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16375, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16578, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16615, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16345, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v16375, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16578, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16615, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v17134, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17165, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17351, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17390, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16345, ⟨#[0, 4, 1, 5, 6, 3, 2], #[0, 2, 6, 5, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v16375, ⟨#[0, 3, 2, 5, 6, 4, 1], #[0, 6, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16578, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16615, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v17134, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17165, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17351, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17390, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17134, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17165, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17351, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17390, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17552, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17567, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17591, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17622, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨61, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-635071384493989435930320331139052263) 24288266630011289939358529204009304064, #[(⟨6, 61, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2355, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2875, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2938, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2939, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2940, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3066, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3898, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03830, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v16184, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16200, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16279, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16330, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16345, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16375, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16578, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16615, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16790, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16814, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17079, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17110, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17134, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17165, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17351, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17390, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16790, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16814, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17079, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17110, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17134, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17165, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17351, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17390, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17464, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17482, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17526, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17541, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17552, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17567, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17591, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17622, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨61, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1754709) 67108864, #[(⟨6, 61, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2355, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2875, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2938, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2939, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2940, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3066, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3898, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03830, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v16184, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16200, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16279, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16330, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16345, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16375, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16578, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16615, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16790, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16814, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17079, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17110, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17134, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17165, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17351, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17390, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16790, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16814, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17079, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17110, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17134, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17165, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17351, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17390, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17464, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17482, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17526, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17541, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17552, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17567, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17591, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17622, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨61, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1754709) 67108864, #[(⟨6, 61, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2355, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2875, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2938, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2939, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2940, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3066, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3898, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03830, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v16184, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16200, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16279, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16330, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16345, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16375, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16578, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16615, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16790, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16814, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17079, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17110, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17134, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17165, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17351, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17390, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16790, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16814, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17079, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17110, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17134, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17165, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17351, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17390, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17464, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17482, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17526, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17541, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17552, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17567, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17591, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17622, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows01632
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01648

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 3, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-3522645) 67108864, #[(⟨3, 7, 0, 0, #[0, 3, 0]⟩, 1), (⟨3, 7, 0, 0, #[0, 4, 0]⟩, -1), (⟨4, 15, 0, 0, #[3, 0, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 3, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[3, 0, 0, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 3, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00083, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00303, ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩), (EN.Certificate.SharedKeys.v00536, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00609, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩), (EN.Certificate.SharedKeys.v00689, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]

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
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 3, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (2796171) 67108864, #[(⟨3, 7, 0, 0, #[0, 3, 0]⟩, 1), (⟨3, 7, 0, 0, #[1, 3, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 3, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 3, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 3, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 3, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00089, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00288, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00536, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00584, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v00689, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]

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
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 3, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-946091) 67108864, #[(⟨3, 7, 0, 0, #[0, 3, 0]⟩, 1), (⟨3, 7, 0, 0, #[0, 3, 1]⟩, -1), (⟨4, 15, 3, 3, #[0, 0, 3, 0]⟩, -1), (⟨4, 31, 1, 1, #[3, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 3, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 3, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00082, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00455, ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩), (EN.Certificate.SharedKeys.v00584, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v00609, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩), (EN.Certificate.SharedKeys.v00689, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1629447) 33554432, #[(⟨4, 15, 0, 0, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 0, #[3, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00303, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00891, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01461, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v01540, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02291, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02435, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02805, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02944, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v03355, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1647613) 33554432, #[(⟨4, 15, 0, 0, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 0, #[2, 1, 0, 0]⟩, -1), (⟨5, 59, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00302, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01118, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01461, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02048, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02291, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02563, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02805, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v03109, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03355, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-135603) 33554432, #[(⟨4, 15, 0, 0, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 0, #[2, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00301, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01182, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v01540, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02048, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02291, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02737, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v02944, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v03109, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03355, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1951517) 67108864, #[(⟨4, 15, 0, 0, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 0, #[2, 0, 0, 1]⟩, -1), (⟨5, 185, 4, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00300, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01968, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02435, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02563, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02805, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02737, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v02944, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v03109, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03355, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (231379) 33554432, #[(⟨5, 31, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 927, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00891, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03838, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04131, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04155, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04646, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04857, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05692, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05746, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06861, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04857, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05692, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05746, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06861, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07330, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07916, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07954, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08162, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-304487) 67108864, #[(⟨5, 31, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00890, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03972, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04131, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04565, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04646, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05496, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05692, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v06661, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06861, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05496, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05692, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v06661, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06861, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07716, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07916, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08072, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08162, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (278867) 33554432, #[(⟨5, 31, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 0, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00889, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04003, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04155, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04565, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04646, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05587, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05746, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06661, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06861, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05587, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v05746, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06661, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06861, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07754, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07954, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08072, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08162, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-24971) 4194304, #[(⟨5, 31, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00888, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04788, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v04857, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05496, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05692, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05587, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05746, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06661, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06861, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07220, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07330, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07716, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07916, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07754, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07954, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08072, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08162, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowDirectOK pattern10 sizeOK10 3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-24971) 4194304, #[(⟨5, 31, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00888, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04788, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v04857, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05496, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05692, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05587, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05746, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06661, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06861, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07220, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07330, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07716, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07916, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07754, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07954, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08072, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08162, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 4 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1267645) 33554432, #[(⟨6, 63, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2431, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2431, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2943, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2943, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3071, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3903, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03838, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15948, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16001, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16005, ⟨#[0, 2, 1, 4, 5, 6, 3], #[0, 2, 1, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16166, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16203, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16376, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16384, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16648, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16203, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16376, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16384, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16648, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16840, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17205, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17212, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17425, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16203, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16376, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16384, ⟨#[0, 3, 2, 5, 6, 4, 1], #[0, 6, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16648, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16840, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17205, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17212, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17425, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16840, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17205, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17212, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17425, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17502, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17599, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17605, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17640, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (263969) 33554432, #[(⟨6, 63, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2431, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2558, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2942, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2943, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3070, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3071, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3966, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03837, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15975, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16001, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16152, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16166, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16347, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16376, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16616, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16648, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16347, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16376, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16616, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16648, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v17166, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17205, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17391, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17425, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16347, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16376, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16616, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16648, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v17166, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17205, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17391, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17425, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17166, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17205, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17391, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17425, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17568, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17599, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17623, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17640, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (1113187) 67108864, #[(⟨6, 63, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 251, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2431, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2558, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2942, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2943, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3070, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3071, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3966, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03836, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15980, ⟨#[0, 2, 1, 4, 5, 6, 3], #[0, 2, 1, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16005, ⟨#[0, 2, 1, 4, 5, 6, 3], #[0, 2, 1, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16152, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16166, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16360, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16384, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16616, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16648, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16360, ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v16384, ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16616, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16648, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v17173, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17212, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17391, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17425, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16360, ⟨#[0, 4, 1, 5, 6, 3, 2], #[0, 2, 6, 5, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v16384, ⟨#[0, 3, 2, 5, 6, 4, 1], #[0, 6, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16616, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16648, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v17173, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17212, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17391, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17425, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17173, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17212, ⟨#[0, 3, 2, 6, 4, 5, 1], #[0, 6, 2, 1, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17391, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17425, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v17574, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17605, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17623, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17640, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (19167) 67108864, #[(⟨6, 63, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3902, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03835, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v16191, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16203, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16347, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16376, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16360, ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16384, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16616, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16648, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16815, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16840, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17166, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17205, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17173, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17212, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17391, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17425, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16815, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16840, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17166, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17205, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17173, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17212, ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17391, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17425, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17483, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17502, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17568, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17599, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17574, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17605, ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17623, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17640, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows01648
end
