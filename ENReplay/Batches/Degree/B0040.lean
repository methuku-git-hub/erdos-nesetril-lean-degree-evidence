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
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P012
public import ENReplay.Keys.P022

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows02560

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-2819417) 67108864, #[(⟨5, 62, 3, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01408, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04115, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04359, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05629, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06753, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05643, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v06759, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08437, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v09297, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07239, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07774, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09973, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10613, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09980, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10620, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11064, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11466, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨62, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-3368815) 33554432, #[(⟨5, 62, 3, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01407, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04243, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04359, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06311, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06753, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06325, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06759, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v09141, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09297, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07587, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v07774, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10332, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10613, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10339, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10620, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11241, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11466, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨62, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1652163) 67108864, #[(⟨5, 62, 3, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01406, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05035, ⟨#[1, 3, 0, 2, 4, 5], #[2, 0, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v05629, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06311, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06753, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07466, ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v08437, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v09141, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09297, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09773, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v09973, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10332, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10613, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10970, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v11064, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11241, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11466, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨62, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1831017) 67108864, #[(⟨5, 62, 3, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01405, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05061, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05643, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v06325, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06759, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v07466, ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v08437, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v09141, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09297, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09780, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v09980, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10339, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10620, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10970, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v11064, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11241, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11466, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨62, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-18927909) 67108864, #[(⟨5, 62, 3, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01404, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07030, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07239, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07587, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v07774, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09773, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v09973, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10332, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10613, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09780, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v09980, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10339, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10620, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10970, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v11064, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11241, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11466, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 4 ⟨126, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-559636232588699190337115915366005) 5111167220120220946834707324076032, #[(⟨6, 126, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04115, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15998, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16072, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16367, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16631, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16369, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16632, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17713, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17885, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16819, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17177, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18326, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18768, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18327, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18769, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19245, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19783, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16828, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17188, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18331, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18774, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18332, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18775, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19249, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19788, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19919, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19970, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20262, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20532, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20263, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20533, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20687, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20754, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨126, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (747813260526801538596647141352301) 5111167220120220946834707324076032, #[(⟨6, 126, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04114, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16040, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16072, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16565, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16631, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16567, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16632, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17860, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17885, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17115, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17177, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18719, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18768, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18720, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18769, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19741, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19783, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17126, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17188, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18725, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18774, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18726, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18775, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19746, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19788, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19944, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19970, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20484, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20532, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20485, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20533, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20717, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20754, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨126, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-2411249445221223008383661875679755) 15333501660360662840504121972228096, #[(⟨6, 126, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2421, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04113, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16273, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16367, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16565, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16631, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17674, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17713, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17860, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17885, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18285, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18326, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18719, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18768, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19211, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19245, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19741, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19783, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18290, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18331, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18725, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18774, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19215, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19249, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19746, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19788, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20223, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20262, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20484, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20532, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20668, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20687, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20717, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20754, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨126, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-8083497) 67108864, #[(⟨6, 126, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2421, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04112, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16275, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16369, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16567, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16632, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17674, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17713, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17860, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17885, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18286, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18327, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18720, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18769, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19211, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19245, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19741, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19783, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18291, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18332, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18726, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18775, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19215, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19249, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19746, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19788, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20224, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20263, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20485, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20533, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20668, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20687, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20717, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20754, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨126, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1162133) 67108864, #[(⟨6, 126, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2874, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04111, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16776, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16819, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17115, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17177, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18285, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18326, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18719, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18768, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18286, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18327, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18720, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18769, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19211, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19245, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19741, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19783, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19898, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19919, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19944, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19970, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20223, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20262, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20484, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20532, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20224, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20263, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20485, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20533, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20668, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20687, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20717, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20754, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨126, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (8506545) 67108864, #[(⟨6, 126, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2874, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04110, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16785, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16828, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17126, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17188, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18290, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18331, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18725, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18774, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18291, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18332, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18726, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18775, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19215, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19249, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19746, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19788, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19898, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19919, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19944, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19970, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20223, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20262, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20484, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20532, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20224, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20263, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20485, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20533, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20668, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20687, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20717, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20754, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-94947) 4194304, #[(⟨4, 30, 1, 1, #[0, 0, 0, 2]⟩, 1), (⟨4, 30, 1, 1, #[0, 0, 0, 3]⟩, -1), (⟨5, 62, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00473, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01429, ⟨#[2, 3, 1, 0, 4], #[3, 2, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v02634, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02783, ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩), (EN.Certificate.SharedKeys.v03223, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v01704, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v03103, ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩), (EN.Certificate.SharedKeys.v03228, ⟨#[4, 2, 0, 1, 3], #[2, 3, 1, 4, 0]⟩), (EN.Certificate.SharedKeys.v03605, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-3206549) 67108864, #[(⟨4, 30, 1, 1, #[0, 0, 0, 2]⟩, 1), (⟨4, 30, 1, 1, #[0, 0, 1, 2]⟩, -1), (⟨5, 62, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00476, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01286, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v02557, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v02629, ⟨#[3, 1, 0, 2, 4], #[2, 1, 3, 0, 4]⟩), (EN.Certificate.SharedKeys.v03091, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v01704, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v03103, ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩), (EN.Certificate.SharedKeys.v03228, ⟨#[4, 2, 0, 1, 3], #[2, 3, 1, 4, 0]⟩), (EN.Certificate.SharedKeys.v03605, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-91431) 16777216, #[(⟨4, 30, 1, 1, #[0, 0, 0, 2]⟩, 1), (⟨4, 30, 1, 1, #[0, 2, 1, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00485, ⟨#[2, 3, 0, 1], #[2, 3, 0, 1]⟩), (EN.Certificate.SharedKeys.v01277, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01696, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02557, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v03091, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02634, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v03223, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v03103, ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩), (EN.Certificate.SharedKeys.v03605, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-602659) 33554432, #[(⟨4, 30, 1, 1, #[0, 0, 0, 2]⟩, 1), (⟨4, 30, 1, 1, #[0, 1, 0, 2]⟩, -1), (⟨5, 62, 4, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00481, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01414, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01696, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02629, ⟨#[3, 1, 0, 2, 4], #[2, 1, 3, 0, 4]⟩), (EN.Certificate.SharedKeys.v03091, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02783, ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩), (EN.Certificate.SharedKeys.v03223, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v03228, ⟨#[4, 2, 0, 1, 3], #[2, 3, 1, 4, 0]⟩), (EN.Certificate.SharedKeys.v03605, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨62, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1488149) 67108864, #[(⟨5, 62, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01429, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04121, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04365, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05650, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06772, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05685, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v06798, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08471, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v09351, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07280, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07847, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10036, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10711, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10050, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10725, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11070, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11473, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows02560
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02576

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨62, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-2710775) 67108864, #[(⟨5, 62, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01428, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04214, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04365, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06339, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06772, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06388, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06798, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v09160, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09351, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07599, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07847, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10379, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10711, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10405, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10725, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11248, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11473, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨62, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-110165) 16777216, #[(⟨5, 62, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01427, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05017, ⟨#[1, 3, 0, 2, 4, 5], #[2, 0, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v05650, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06339, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06772, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07442, ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v08471, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v09160, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09351, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09761, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v10036, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10379, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10711, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10958, ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩), (EN.Certificate.SharedKeys.v11070, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11248, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11473, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨62, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-190359) 16777216, #[(⟨5, 62, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01426, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05065, ⟨#[1, 3, 2, 0, 4, 5], #[3, 0, 2, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v05685, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v06388, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06798, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v07442, ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v08471, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v09160, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09351, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09795, ⟨#[3, 5, 1, 0, 2, 4], #[3, 2, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v10050, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10405, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10725, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10958, ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩), (EN.Certificate.SharedKeys.v11070, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11248, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11473, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨62, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-2529709) 67108864, #[(⟨5, 62, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01425, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07077, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07280, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07599, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07847, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09761, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v10036, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10379, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10711, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09795, ⟨#[3, 5, 1, 0, 2, 4], #[3, 2, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v10050, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10405, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10725, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10958, ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩), (EN.Certificate.SharedKeys.v11070, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11248, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11473, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 4 ⟨126, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-3230851720862695222983033915491) 20282409603651670423947251286016, #[(⟨6, 126, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7741, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04121, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15999, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16073, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16370, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16634, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16375, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16638, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17718, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17893, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16830, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17193, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18340, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18788, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18342, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18790, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19257, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19800, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16830, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17193, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18340, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18788, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18342, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18790, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19257, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19800, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19923, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19977, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20272, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20547, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20274, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20549, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20688, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20755, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨126, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-350227) 16777216, #[(⟨6, 126, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7804, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04120, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16042, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16073, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16569, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16634, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16576, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16638, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17863, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17893, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17131, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17193, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18730, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18788, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18734, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18790, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19758, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19800, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17131, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17193, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18730, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18788, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18734, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18790, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19758, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19800, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19949, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19977, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20499, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20547, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20501, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20549, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20718, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20755, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨126, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-780985657446971615434631101795) 20282409603651670423947251286016, #[(⟨6, 126, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2421, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7868, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04119, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16276, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16370, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16569, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16634, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17675, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17718, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17863, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17893, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18292, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18340, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18730, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18788, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19223, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19257, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19758, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19800, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18292, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18340, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18730, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18788, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19223, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19257, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19758, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19800, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20233, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20272, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20499, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20547, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20669, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20688, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20718, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20755, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨126, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-4696177) 67108864, #[(⟨6, 126, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2421, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7868, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04118, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16281, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16375, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16576, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16638, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17675, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17718, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17863, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17893, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18296, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18342, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18734, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18790, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19223, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19257, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19758, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19800, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18296, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18342, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18734, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18790, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19223, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19257, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19758, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19800, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20235, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20274, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20501, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20549, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20669, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20688, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20718, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20755, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨126, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (4931579) 67108864, #[(⟨6, 126, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2874, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04117, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16787, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16830, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17131, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17193, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18292, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18340, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18730, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18788, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18296, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18342, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18734, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18790, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19223, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19257, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19758, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19800, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19901, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19923, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19949, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19977, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20233, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20272, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20499, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20547, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20235, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20274, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20501, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20549, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20669, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20688, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20718, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20755, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowDirectOK pattern8 sizeOK8 4 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (4931579) 67108864, #[(⟨6, 126, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2874, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 3), #[0, 2, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-5218591) 67108864, #[(⟨4, 30, 1, 2, #[0, 2, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[0, 3, 0, 0]⟩, -1), (⟨5, 62, 4, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 2, 0, 0, 0]⟩, -2), (⟨5, 254, 1, 3, #[0, 2, 0, 0, 0]⟩, -2), (⟨5, 254, 3, 6, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00501, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01445, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01720, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v02710, ⟨#[3, 1, 0, 2, 4], #[2, 1, 3, 0, 4]⟩), (EN.Certificate.SharedKeys.v03140, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02710, ⟨#[3, 1, 2, 0, 4], #[3, 1, 2, 0, 4]⟩), (EN.Certificate.SharedKeys.v03140, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03239, ⟨#[4, 3, 0, 1, 2], #[2, 3, 4, 1, 0]⟩), (EN.Certificate.SharedKeys.v03622, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨30, (0, 2), (0, 3), #[0, 2, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1760405) 33554432, #[(⟨4, 30, 1, 2, #[0, 2, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[1, 2, 0, 0]⟩, -1), (⟨5, 62, 1, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 2, 0, 0]⟩, -2), (⟨5, 254, 1, 3, #[0, 2, 0, 0, 0]⟩, -2), (⟨5, 254, 1, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00508, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01303, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01720, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v02574, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v03140, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02574, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v03140, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03149, ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩), (EN.Certificate.SharedKeys.v03622, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨30, (0, 2), (0, 3), #[0, 2, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-498769) 67108864, #[(⟨4, 30, 1, 2, #[0, 2, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[0, 2, 0, 1]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 3, 6, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00500, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v01335, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v02574, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v02710, ⟨#[3, 1, 0, 2, 4], #[2, 1, 3, 0, 4]⟩), (EN.Certificate.SharedKeys.v03140, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v01728, ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩), (EN.Certificate.SharedKeys.v03149, ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩), (EN.Certificate.SharedKeys.v03239, ⟨#[4, 3, 0, 1, 2], #[2, 3, 4, 1, 0]⟩), (EN.Certificate.SharedKeys.v03622, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowDirectOK pattern12 sizeOK12 2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-498769) 67108864, #[(⟨4, 30, 1, 2, #[0, 2, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[0, 2, 0, 1]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 3, 6, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 2, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨62, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1721181) 33554432, #[(⟨5, 62, 4, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1751, 7, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2013, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01445, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04126, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04371, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05664, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06785, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05664, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v06785, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08477, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v09357, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07285, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07853, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10043, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10718, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10043, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10718, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11075, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11479, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨62, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (697487) 67108864, #[(⟨5, 62, 4, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01444, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04220, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04371, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06353, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06785, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06353, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06785, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v09166, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09357, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07605, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07853, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10386, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10718, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10386, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10718, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11254, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11479, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows02576
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02592

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨62, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (809743) 67108864, #[(⟨5, 62, 4, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01443, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05042, ⟨#[1, 3, 0, 2, 4, 5], #[2, 0, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v05664, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06353, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06785, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07455, ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v08477, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v09166, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09357, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09788, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v10043, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10386, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10718, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10964, ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩), (EN.Certificate.SharedKeys.v11075, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11254, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11479, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowDirectOK pattern0 sizeOK0 2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (809743) 67108864, #[(⟨5, 62, 4, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨62, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-5430639) 67108864, #[(⟨5, 62, 4, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1885, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1916, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2012, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01442, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07083, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07285, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07605, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07853, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09788, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v10043, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10386, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10718, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09788, ⟨#[3, 4, 2, 0, 1, 5], #[3, 4, 2, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v10043, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10386, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10718, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10964, ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩), (EN.Certificate.SharedKeys.v11075, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11254, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11479, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 4 ⟨126, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1638693057539740945469371662585) 20282409603651670423947251286016, #[(⟨6, 126, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6583, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6909, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 7101, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7741, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8125, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04126, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16000, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16074, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16372, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16636, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16372, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16636, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17719, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17894, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16831, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17194, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18341, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18789, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18341, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18789, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19258, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19801, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16831, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17194, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18341, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18789, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18341, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18789, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19258, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19801, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19924, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19978, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20273, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20548, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20273, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20548, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20689, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20756, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨126, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-406642564437763137076691027210045599) 6928187166872959493434445777785061376, #[(⟨6, 126, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6652, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6909, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 7164, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7804, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04125, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16043, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16074, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16571, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16636, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16571, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16636, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17864, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17894, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17132, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17194, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18731, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18789, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18731, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18789, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19759, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19801, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17132, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17194, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18731, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18789, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18731, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18789, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19759, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19801, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19950, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19978, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20500, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20548, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20500, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20548, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20719, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20756, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨126, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-293757) 33554432, #[(⟨6, 126, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2421, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7868, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04124, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16278, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16372, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16571, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16636, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17677, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17719, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17864, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17894, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18293, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18341, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18731, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18789, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19224, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19258, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19759, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19801, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18293, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18341, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18731, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18789, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19224, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19258, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19759, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19801, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20234, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20273, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20500, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20548, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20670, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20689, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20719, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20756, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowDirectOK pattern5 sizeOK5 2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-293757) 33554432, #[(⟨6, 126, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2421, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7868, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨126, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-4326903) 67108864, #[(⟨6, 126, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2874, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7869, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7932, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8124, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04123, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16788, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16831, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17132, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17194, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18293, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18341, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18731, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18789, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18293, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18341, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18731, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18789, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19224, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19258, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19759, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19801, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19902, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19924, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19950, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19978, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20234, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20273, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20500, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20548, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20234, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20273, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20500, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20548, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20670, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20689, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20719, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20756, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowDirectOK pattern7 sizeOK7 4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-4326903) 67108864, #[(⟨6, 126, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2874, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7869, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7932, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8124, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-973801) 67108864, #[(⟨4, 31, 0, 0, #[0, 2, 0, 0]⟩, 1), (⟨4, 31, 0, 0, #[0, 3, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 0, 0, #[0, 2, 0, 0, 0]⟩, -2), (⟨5, 495, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00536, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01461, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01757, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v02805, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v03284, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02805, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03284, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03535, ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v03651, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨31, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-43473) 16777216, #[(⟨4, 31, 0, 0, #[0, 2, 0, 0]⟩, 1), (⟨4, 31, 0, 0, #[1, 2, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 2, 0, 0, 0]⟩, -2), (⟨5, 255, 0, 0, #[0, 2, 0, 0, 0]⟩, -2), (⟨5, 495, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00539, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01456, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01757, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v02799, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v03284, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02799, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03284, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03530, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v03651, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨31, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1166481) 67108864, #[(⟨4, 31, 0, 0, #[0, 2, 0, 0]⟩, 1), (⟨4, 31, 0, 0, #[0, 2, 0, 1]⟩, -1), (⟨5, 187, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00535, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v02211, ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v02799, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02805, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v03284, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v03267, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v03530, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v03535, ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v03651, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowDirectOK pattern11 sizeOK11 2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1166481) 67108864, #[(⟨4, 31, 0, 0, #[0, 2, 0, 0]⟩, 1), (⟨4, 31, 0, 0, #[0, 2, 0, 1]⟩, -1), (⟨5, 187, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 2, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-724581) 33554432, #[(⟨5, 63, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1759, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01461, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04131, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04376, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05692, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06816, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05692, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06816, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08483, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09363, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07301, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07872, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10057, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10732, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10057, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10732, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11306, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11641, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨63, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-228119) 16777216, #[(⟨5, 63, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1789, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01460, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04258, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04376, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06409, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06816, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06409, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06816, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v09183, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09363, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07630, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07872, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10417, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10732, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10417, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10732, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11486, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11641, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨63, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-288709) 67108864, #[(⟨5, 63, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01459, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05268, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05692, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06409, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06816, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08397, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v08483, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09183, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09363, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09805, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10057, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10417, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10732, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11081, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11306, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11486, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11641, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows02592
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02608

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-288709) 67108864, #[(⟨5, 63, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01459, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05268, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05692, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06409, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06816, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08397, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v08483, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09183, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09363, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09805, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10057, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10417, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10732, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11081, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11306, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11486, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11641, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨63, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-107599) 33554432, #[(⟨5, 63, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01458, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07102, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07301, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07630, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07872, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09805, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10057, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10417, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10732, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09805, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10057, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10417, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10732, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11081, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11306, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11486, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11641, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 4 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-269221) 16777216, #[(⟨6, 127, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6591, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6911, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 7103, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7743, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04131, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16001, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16075, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16376, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16641, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16376, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16641, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17720, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17895, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16834, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17197, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18343, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18791, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18343, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18791, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19301, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19853, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16834, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17197, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18343, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18791, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18343, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18791, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19301, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19853, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19925, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19979, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20323, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20608, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20323, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20608, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20727, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20784, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-8825) 16777216, #[(⟨6, 127, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6653, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6911, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 7166, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7805, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04130, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16046, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16075, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16579, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16641, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16579, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16641, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17867, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17895, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17135, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17197, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18736, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18791, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18736, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18791, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19802, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19853, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17135, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17197, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18736, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18791, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18736, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18791, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19802, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19853, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19952, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19979, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20550, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20608, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20550, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20608, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20757, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20784, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-130717) 67108864, #[(⟨6, 127, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2423, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04129, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16311, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16376, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16579, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16641, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17706, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17720, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17867, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17895, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18298, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18343, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18736, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18791, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19259, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19301, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19802, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19853, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18298, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18343, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18736, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18791, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19259, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19301, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19802, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19853, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20275, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20323, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20550, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20608, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20690, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20727, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20757, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20784, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowDirectOK pattern4 sizeOK4 2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-130717) 67108864, #[(⟨6, 127, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2423, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-19003) 2097152, #[(⟨6, 127, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2875, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7871, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04128, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16791, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16834, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17135, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17197, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18298, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18343, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18736, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18791, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18298, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18343, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18736, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18791, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19259, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19301, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19802, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19853, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19904, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19925, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19952, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19979, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20275, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20323, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20550, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20608, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20275, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20323, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20550, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20608, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20690, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20727, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20757, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20784, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowDirectOK pattern6 sizeOK6 4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-19003) 2097152, #[(⟨6, 127, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2875, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7871, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1726771) 16777216, #[(⟨4, 31, 0, 1, #[2, 0, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[3, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00574, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01482, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01774, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v02818, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v03306, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02860, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03322, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03560, ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v03685, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-942625) 16777216, #[(⟨4, 31, 0, 1, #[2, 0, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[2, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00573, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01513, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01774, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v02875, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v03306, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02896, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03322, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03575, ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v03685, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-2618799) 33554432, #[(⟨4, 31, 0, 1, #[2, 0, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[2, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00572, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v02100, ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v02818, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02875, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v03306, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v03206, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v03560, ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v03575, ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v03685, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-7923517) 67108864, #[(⟨4, 31, 0, 1, #[2, 0, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[2, 0, 0, 1]⟩, -1), (⟨5, 187, 4, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00571, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v02232, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02860, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02896, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03322, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03206, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v03560, ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v03575, ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v03685, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-377677) 33554432, #[(⟨5, 63, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01482, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04137, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04382, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05697, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06823, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05711, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06829, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08493, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v09375, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07313, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07891, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10069, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10744, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10083, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10758, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11313, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11648, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1453005) 67108864, #[(⟨5, 63, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01481, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04265, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v04382, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06416, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06823, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06423, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06829, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v09190, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09375, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07643, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v07891, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10424, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10744, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10438, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10758, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11493, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11648, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1325755) 67108864, #[(⟨5, 63, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01480, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05226, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05697, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06416, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06823, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08356, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v08493, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v09190, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09375, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09812, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10069, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10424, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10744, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11088, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11313, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11493, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11648, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-236409) 8388608, #[(⟨5, 63, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 0, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01479, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05275, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05711, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06423, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06829, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08356, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v08493, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v09190, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09375, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09826, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10083, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10438, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10758, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11088, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11313, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11493, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11648, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows02608
end
