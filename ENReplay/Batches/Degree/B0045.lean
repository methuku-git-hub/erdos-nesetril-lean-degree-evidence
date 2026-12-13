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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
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
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P012
public import ENReplay.Keys.P022
public import ENReplay.Keys.P037

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows02880

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (665461) 16777216, #[(⟨5, 62, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01381, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05048, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05620, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06303, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06745, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07470, ⟨#[2, 5, 0, 1, 3, 4], #[2, 3, 0, 4, 5, 1]⟩), (EN.Certificate.SharedKeys.v08420, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v09128, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09275, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09763, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09950, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10312, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10583, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10959, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11050, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11233, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11458, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowDirectOK pattern0 sizeOK0 2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (665461) 16777216, #[(⟨5, 62, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-2234535) 33554432, #[(⟨5, 62, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 922, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1885, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1916, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2012, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01380, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07015, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07219, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07568, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v07753, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09763, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09950, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10312, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10583, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09763, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v09950, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10312, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10583, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10959, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11050, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11233, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11458, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 4 ⟨246, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-11881155) 67108864, #[(⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7086, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15340, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04250, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16038, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16095, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16954, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17250, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16954, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17250, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18873, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19350, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17124, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17336, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19122, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19632, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19122, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19632, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20839, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20971, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17288, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17345, ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v19540, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19650, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19540, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19650, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20951, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20994, ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20142, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20422, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21122, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21165, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21122, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21165, ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v21222, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21256, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨246, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-5837395) 67108864, #[(⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7086, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15340, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04249, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16045, ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩), (EN.Certificate.SharedKeys.v16095, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16966, ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17250, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16966, ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v17250, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18882, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19350, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17284, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17336, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19522, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19632, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19522, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19632, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20938, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20971, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17128, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17345, ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v19133, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19650, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19133, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19650, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20856, ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20994, ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20155, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v20422, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21129, ⟨#[2, 0, 3, 5, 6, 4, 1], #[1, 6, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v21165, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21129, ⟨#[2, 0, 5, 3, 6, 4, 1], #[1, 6, 0, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21165, ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v21228, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21256, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨246, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-5201673) 67108864, #[(⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04248, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16871, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16954, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16966, ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17250, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18837, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18873, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18882, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19350, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19032, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19122, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19522, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19632, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v20812, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20839, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20938, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20971, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19043, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19540, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19133, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19650, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20821, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20951, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20856, ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20994, ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21095, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21122, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21129, ⟨#[2, 0, 3, 5, 6, 4, 1], #[1, 6, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v21165, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21185, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21222, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21228, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21256, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowDirectOK pattern5 sizeOK5 2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-5201673) 67108864, #[(⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨246, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-2584109) 67108864, #[(⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2936, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15276, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04247, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17021, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17124, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17284, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17336, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19032, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19122, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19522, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19632, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19032, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19122, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19522, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19632, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20812, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20839, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20938, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20971, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20103, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20142, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20155, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v20422, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21095, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21122, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21129, ⟨#[2, 0, 3, 5, 6, 4, 1], #[1, 6, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v21165, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21095, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21122, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21129, ⟨#[2, 0, 5, 3, 6, 4, 1], #[1, 6, 0, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21165, ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v21185, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21222, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21228, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21256, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨246, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (3183877) 67108864, #[(⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2936, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15276, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04246, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17025, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17288, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17128, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17345, ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v19043, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19540, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19133, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19650, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19043, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19540, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19133, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19650, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20821, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20951, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20856, ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20994, ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20103, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20142, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20155, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v20422, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21095, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21122, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21129, ⟨#[2, 0, 3, 5, 6, 4, 1], #[1, 6, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v21165, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21095, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21122, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21129, ⟨#[2, 0, 5, 3, 6, 4, 1], #[1, 6, 0, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21165, ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v21185, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21222, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21228, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21256, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨246, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (977279) 33554432, #[(⟨6, 246, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3054, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7086, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 15277, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3064, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15340, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04254, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16041, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16096, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16957, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17251, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16957, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17251, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18875, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19351, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17125, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17338, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19124, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19635, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19124, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19635, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20843, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20976, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17285, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17338, ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v19525, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19635, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19525, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19635, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20941, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20976, ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20144, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20424, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21125, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21166, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21125, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21166, ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v21224, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21257, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨246, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (977279) 33554432, #[(⟨6, 246, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3054, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7086, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 15340, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2940, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04254, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16041, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16096, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16957, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17251, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16957, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17251, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18875, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19351, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17125, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17338, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19124, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19635, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19124, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19635, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20843, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20976, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17285, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17338, ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v19525, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19635, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19525, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19635, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20941, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20976, ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20144, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20424, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21125, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21166, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21125, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21166, ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v21224, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21257, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨246, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-16426957) 67108864, #[(⟨6, 246, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3054, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7150, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15276, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15340, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15796, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04253, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v16872, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16957, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16957, ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17251, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18838, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18875, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18875, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19351, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19034, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19124, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19525, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19635, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v20814, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20843, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20941, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20976, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19034, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19525, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19124, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19635, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20814, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20941, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20843, ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20976, ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21097, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21125, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21125, ⟨#[2, 0, 3, 5, 6, 4, 1], #[1, 6, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v21166, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21186, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21224, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21224, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21257, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowDirectOK pattern11 sizeOK11 2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-16426957) 67108864, #[(⟨6, 246, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3054, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7150, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15276, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15340, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15796, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨246, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (840855) 8388608, #[(⟨6, 246, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2936, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15276, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7930, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 15799, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04252, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17022, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17125, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17285, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17338, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19034, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19124, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19525, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19635, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19034, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19124, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19525, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19635, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20814, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20843, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20941, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20976, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20105, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20144, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20144, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v20424, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21097, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21125, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21125, ⟨#[2, 0, 3, 5, 6, 4, 1], #[1, 6, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v21166, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21097, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21125, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21125, ⟨#[2, 0, 5, 3, 6, 4, 1], #[1, 6, 0, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21166, ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v21186, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21224, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21224, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21257, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨246, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (840855) 8388608, #[(⟨6, 246, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2936, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15276, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7930, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 15799, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15807, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04252, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17022, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17125, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17285, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17338, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19034, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19124, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19525, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19635, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19034, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19124, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19525, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19635, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20814, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20843, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20941, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20976, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20105, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20144, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20144, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v20424, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21097, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21125, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21125, ⟨#[2, 0, 3, 5, 6, 4, 1], #[1, 6, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v21166, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21097, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21125, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21125, ⟨#[2, 0, 5, 3, 6, 4, 1], #[1, 6, 0, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21166, ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v21186, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21224, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21224, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21257, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 2 ⟨31, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-864435) 67108864, #[(⟨4, 31, 0, 0, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 0, 0, #[1, 2, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 255, 0, 0, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 495, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[1, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00539, ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩), (EN.Certificate.SharedKeys.v01460, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01758, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v02804, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v03285, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02804, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03285, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03534, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v03652, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows02880
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02896

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-864435) 67108864, #[(⟨4, 31, 0, 0, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 0, 0, #[1, 2, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 255, 0, 0, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 495, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[1, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00539, ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩), (EN.Certificate.SharedKeys.v01460, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01758, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v02804, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v03285, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02804, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03285, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03534, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v03652, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨31, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-437173) 67108864, #[(⟨4, 31, 0, 0, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 0, 0, #[1, 1, 0, 1]⟩, -1), (⟨5, 187, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 255, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 495, 0, 0, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 0, #[1, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00538, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v02212, ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v02804, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02804, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v03285, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v03268, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v03534, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v03534, ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v03652, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowDirectOK pattern1 sizeOK1 2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-437173) 67108864, #[(⟨4, 31, 0, 0, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 0, 0, #[1, 1, 0, 1]⟩, -1), (⟨5, 187, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 255, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 495, 0, 0, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 0, #[1, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-808011) 67108864, #[(⟨5, 63, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1789, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01456, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04258, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v04375, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06408, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06815, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06408, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06815, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v09182, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09362, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07630, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v07871, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10416, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10731, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10416, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10731, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11484, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11639, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-338503) 16777216, #[(⟨5, 63, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1759, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01460, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04130, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04375, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05691, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06815, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05691, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06815, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08482, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09362, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07300, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07871, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10056, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10731, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10056, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10731, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11304, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11639, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-234541) 33554432, #[(⟨5, 63, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 695, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01455, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05266, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05691, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06408, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06815, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08395, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v08482, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09182, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09362, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09804, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10056, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10416, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10731, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11079, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11304, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11484, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11639, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowDirectOK pattern5 sizeOK5 2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-234541) 33554432, #[(⟨5, 63, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 695, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-545349) 67108864, #[(⟨5, 63, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 923, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01454, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07101, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07300, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07630, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v07871, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09804, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10056, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10416, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10731, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09804, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10056, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10416, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10731, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11079, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11304, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11484, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11639, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 4 ⟨247, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-289759) 67108864, #[(⟨6, 247, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7087, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 15279, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3065, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04258, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16046, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16097, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16969, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17254, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16969, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17254, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18886, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19355, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17135, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17352, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19143, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19660, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19143, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19660, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20857, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20995, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17296, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17352, ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v19550, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19660, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19550, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19660, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20953, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20995, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20166, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20436, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21131, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21258, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21131, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21258, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21333, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21375, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨247, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-289759) 67108864, #[(⟨6, 247, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7087, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 15341, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04258, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16046, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16097, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16969, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17254, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16969, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17254, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18886, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19355, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17135, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17352, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19143, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19660, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19143, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19660, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20857, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20995, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17296, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17352, ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v19550, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19660, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19550, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19660, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20953, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20995, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20166, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20436, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21131, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21258, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21131, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21258, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21333, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21375, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨247, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-331577) 67108864, #[(⟨6, 247, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04257, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v16875, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16969, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16969, ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17254, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18842, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18886, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18886, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19355, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19053, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19143, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19550, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19660, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v20823, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20857, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20953, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20995, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19053, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19550, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19143, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19660, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20823, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20953, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20857, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20995, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21100, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21131, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21131, ⟨#[1, 0, 3, 6, 5, 4, 2], #[1, 0, 6, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v21258, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21289, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21333, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21333, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21375, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowDirectOK pattern10 sizeOK10 2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-331577) 67108864, #[(⟨6, 247, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨247, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-182637) 67108864, #[(⟨6, 247, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2937, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7931, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 15863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04256, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17032, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17135, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17296, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17352, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19053, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19143, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19550, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19660, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19053, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19143, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19550, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19660, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20823, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20857, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20953, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20995, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20117, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20166, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20166, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v20436, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21100, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21131, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21131, ⟨#[1, 0, 3, 6, 5, 4, 2], #[1, 0, 6, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v21258, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21100, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21131, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21131, ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v21258, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21289, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21333, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21333, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21375, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨247, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-182637) 67108864, #[(⟨6, 247, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2937, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7931, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 15863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04256, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17032, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17135, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17296, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17352, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19053, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19143, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19550, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19660, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19053, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19143, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19550, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19660, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20823, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20857, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20953, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20995, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20117, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20166, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20166, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v20436, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21100, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21131, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21131, ⟨#[1, 0, 3, 6, 5, 4, 2], #[1, 0, 6, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v21258, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21100, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21131, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21131, ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v21258, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21289, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21333, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21333, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21375, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (262769) 67108864, #[(⟨4, 31, 0, 1, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[2, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[1, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00573, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01481, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01773, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v02817, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v03305, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02859, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03321, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03559, ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v03684, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (298393) 67108864, #[(⟨4, 31, 0, 1, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[1, 2, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[1, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00569, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01518, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01773, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v02880, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v03305, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02901, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03321, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03580, ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v03684, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows02896
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02912

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (105489) 33554432, #[(⟨4, 31, 0, 1, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[1, 1, 1, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 495, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[1, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00568, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v02099, ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v02817, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v02880, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v03305, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v03205, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v03559, ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v03580, ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v03684, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-230865) 8388608, #[(⟨4, 31, 0, 1, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[1, 1, 0, 1]⟩, -1), (⟨5, 187, 4, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 495, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[1, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00567, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v02231, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02859, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02901, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03321, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03205, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v03559, ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v03580, ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v03684, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨63, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-371237) 67108864, #[(⟨5, 63, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01513, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04265, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04392, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06436, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06841, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06450, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06847, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v09208, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09393, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07643, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07903, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10451, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10771, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10458, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10778, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11522, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11677, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨63, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-358491) 67108864, #[(⟨5, 63, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01518, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04148, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04392, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05724, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06841, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05731, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06847, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08505, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09393, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07318, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07903, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10089, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10771, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10096, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10778, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11337, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11677, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨63, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-766969) 33554432, #[(⟨5, 63, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 695, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01512, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05287, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05724, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06436, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06841, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08407, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v08505, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09208, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09393, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09832, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10089, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10451, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10771, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11112, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11337, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11522, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11677, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨63, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-809241) 67108864, #[(⟨5, 63, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 695, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01511, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05301, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05731, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06450, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06847, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08407, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v08505, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09208, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09393, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09839, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10096, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10458, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10778, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11112, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11337, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11522, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11677, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨63, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-272295) 33554432, #[(⟨5, 63, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 923, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01510, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07121, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07318, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07643, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07903, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09832, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10089, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10451, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10771, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09839, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10096, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10458, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10778, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11112, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11337, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11522, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11677, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowDirectOK pattern6 sizeOK6 4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-992441) 67108864, #[(⟨5, 63, 0, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01481, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04136, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04381, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05696, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06822, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05710, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06828, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08492, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v09374, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07312, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07890, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10068, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10743, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10082, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10757, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11311, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11646, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨63, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-230003) 33554432, #[(⟨5, 63, 0, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01476, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04264, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v04381, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06415, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06822, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06422, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06828, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v09189, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09374, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07642, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v07890, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10423, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10743, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10437, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10757, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11491, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11646, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨63, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-146807) 8388608, #[(⟨5, 63, 0, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1759, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01475, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05224, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05696, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06415, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06822, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08353, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v08492, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v09189, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09374, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09811, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10068, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10423, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10743, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11086, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11311, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11491, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11646, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨63, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-386965) 67108864, #[(⟨5, 63, 0, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 1, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 695, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1759, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01474, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05273, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05710, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06422, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06828, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08353, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v08492, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v09189, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09374, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09825, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10082, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10437, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10757, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11086, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11311, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11491, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11646, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨63, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-2651991) 67108864, #[(⟨5, 63, 0, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 923, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01473, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07114, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07312, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07642, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v07890, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09811, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10068, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10423, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10743, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09825, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10082, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10437, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10757, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11086, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11311, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11491, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11646, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 4 ⟨247, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-60739) 67108864, #[(⟨6, 247, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04265, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16047, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16098, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16970, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17255, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16972, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17256, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18888, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19357, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17137, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17354, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19145, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19662, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19146, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19663, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20859, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20997, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17300, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17358, ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v19555, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19666, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19557, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19668, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20957, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21000, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20169, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20439, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21133, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21260, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21135, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21262, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21334, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21376, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨247, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (692931) 67108864, #[(⟨6, 247, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04264, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16049, ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩), (EN.Certificate.SharedKeys.v16098, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16974, ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17255, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16975, ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v17256, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18890, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19357, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17297, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17354, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19551, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19662, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19552, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19663, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20954, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20997, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17140, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17358, ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v19148, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19666, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19150, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19668, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20861, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21000, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20171, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v20439, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21136, ⟨#[1, 0, 3, 6, 5, 4, 2], #[1, 0, 6, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v21260, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21138, ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v21262, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21336, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21376, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨247, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-568045) 67108864, #[(⟨6, 247, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2923, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04263, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16876, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16970, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16974, ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17255, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18843, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18888, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18890, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19357, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19054, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19145, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19551, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19662, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v20824, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20859, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20954, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20997, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19057, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19555, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19148, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19666, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20826, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20957, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20861, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21000, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21101, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21133, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21136, ⟨#[1, 0, 3, 6, 5, 4, 2], #[1, 0, 6, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v21260, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21290, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21334, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21336, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21376, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨247, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-65805) 16777216, #[(⟨6, 247, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2923, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04262, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16877, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16972, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16975, ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v17256, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18843, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18888, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18890, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19357, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19055, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19146, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19552, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19663, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20824, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20859, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20954, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20997, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19059, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19557, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19150, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19668, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20826, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20957, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20861, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21000, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21103, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21135, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21138, ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v21262, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21290, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21334, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21336, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21376, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows02912
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02928

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨247, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (879679) 67108864, #[(⟨6, 247, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2937, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04261, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17033, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17137, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17297, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17354, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19054, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19145, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19551, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19662, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19055, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19146, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19552, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19663, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20824, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20859, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20954, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20997, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20119, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20169, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20171, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v20439, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21101, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21133, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21136, ⟨#[1, 0, 3, 6, 5, 4, 2], #[1, 0, 6, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v21260, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21103, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21135, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21138, ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v21262, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21290, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21334, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21336, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21376, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨247, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (45543) 16777216, #[(⟨6, 247, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2937, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04260, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17036, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17300, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17140, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17358, ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v19057, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19555, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19148, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19666, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19059, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19557, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19150, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19668, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20826, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20957, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20861, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21000, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20119, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20169, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20171, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v20439, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21101, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21133, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21136, ⟨#[1, 0, 3, 6, 5, 4, 2], #[1, 0, 6, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v21260, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21103, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21135, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21138, ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v21262, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21290, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21334, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21336, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21376, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowDirectOK pattern1 sizeOK1 5 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-28625) 8388608, #[(⟨5, 63, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1759, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01497, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04142, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04386, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05717, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06834, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05717, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06834, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08498, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09380, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07306, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07883, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10075, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10750, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10075, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10750, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11317, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11652, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨63, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-222537) 67108864, #[(⟨5, 63, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1789, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01493, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04270, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v04386, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06429, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06834, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06429, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06834, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v09195, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09380, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07635, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v07883, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10430, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10750, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10430, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10750, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11497, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11652, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨63, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-92337) 16777216, #[(⟨5, 63, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 695, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1759, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01492, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05280, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05717, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06429, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06834, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08401, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v08498, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09195, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09380, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09818, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10075, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10430, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10750, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11092, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11317, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11497, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11652, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowDirectOK pattern4 sizeOK4 2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-92337) 16777216, #[(⟨5, 63, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 695, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1759, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-370559) 67108864, #[(⟨5, 63, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 923, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01491, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07107, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07306, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07635, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v07883, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09818, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10075, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10430, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10750, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09818, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10075, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10430, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10750, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11092, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11317, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11497, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11652, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowDirectOK pattern6 sizeOK6 4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨247, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-47129) 33554432, #[(⟨6, 247, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7087, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04271, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16048, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16099, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16973, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17257, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16973, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17257, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18889, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19358, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17138, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17355, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19147, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19664, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19147, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19664, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20860, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20998, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17299, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17357, ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v19556, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19667, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19556, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19667, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20958, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21001, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20168, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20438, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21134, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21261, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21134, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21261, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21335, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21377, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨247, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-143063) 33554432, #[(⟨6, 247, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7087, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04270, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16050, ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩), (EN.Certificate.SharedKeys.v16099, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16976, ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17257, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16976, ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v17257, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18891, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19358, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17298, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17355, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19553, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19664, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19553, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19664, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20955, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20998, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17139, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17357, ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v19149, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19667, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19149, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19667, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20862, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21001, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20170, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v20438, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21137, ⟨#[1, 0, 3, 6, 5, 4, 2], #[1, 0, 6, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v21261, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21137, ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v21261, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21337, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21377, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨247, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (109073) 67108864, #[(⟨6, 247, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04269, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16878, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16973, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16976, ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17257, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18844, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18889, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18891, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19358, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19056, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19147, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19553, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19664, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v20825, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20860, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20955, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20998, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19058, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19556, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19149, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19667, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20827, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20958, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20862, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21001, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21102, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21134, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21137, ⟨#[1, 0, 3, 6, 5, 4, 2], #[1, 0, 6, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v21261, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21291, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21335, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21337, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21377, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowDirectOK pattern9 sizeOK9 2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (109073) 67108864, #[(⟨6, 247, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨247, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-264495) 67108864, #[(⟨6, 247, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2937, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04268, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17034, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17138, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17298, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17355, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19056, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19147, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19553, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19664, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19056, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19147, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19553, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19664, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20825, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20860, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20955, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20998, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20118, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20168, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20170, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v20438, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21102, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21134, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21137, ⟨#[1, 0, 3, 6, 5, 4, 2], #[1, 0, 6, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v21261, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21102, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21134, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21137, ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v21261, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21291, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21335, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21337, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21377, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨247, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (287165) 33554432, #[(⟨6, 247, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2937, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04267, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17035, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17299, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17139, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17357, ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v19058, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19556, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19149, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19667, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19058, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19556, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19149, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19667, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20827, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20958, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20862, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21001, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20118, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20168, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20170, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v20438, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21102, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21134, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21137, ⟨#[1, 0, 3, 6, 5, 4, 2], #[1, 0, 6, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v21261, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21102, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21134, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21137, ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v21261, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21291, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21335, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21337, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21377, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-131913) 8388608, #[(⟨4, 31, 1, 1, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[2, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 2, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00608, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01539, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01789, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v02803, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v03354, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02942, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v03478, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03532, ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩), (EN.Certificate.SharedKeys.v03716, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-164815) 16777216, #[(⟨4, 31, 1, 1, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[1, 2, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00604, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01676, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01789, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03032, ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩), (EN.Certificate.SharedKeys.v03354, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v03074, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03478, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03614, ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩), (EN.Certificate.SharedKeys.v03716, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-15843) 1048576, #[(⟨4, 31, 1, 1, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[1, 1, 1, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 495, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00603, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v02041, ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v02803, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v03032, ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩), (EN.Certificate.SharedKeys.v03354, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v03097, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v03532, ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩), (EN.Certificate.SharedKeys.v03614, ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩), (EN.Certificate.SharedKeys.v03716, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows02928
end
