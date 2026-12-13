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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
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
public import EN.Certificate.ReplayMin.Minimum2
public import EN.Certificate.ReplayMin.Minimum3
public import ENReplay.Keys.P000
public import ENReplay.Keys.P001
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows02048

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (1, 2), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (621233) 16777216, #[(⟨4, 13, 2, 3, #[0, 1, 0, 1]⟩, 1), (⟨4, 13, 2, 3, #[0, 1, 0, 2]⟩, -1), (⟨5, 58, 1, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 220, 2, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00258, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01071, ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩), (EN.Certificate.SharedKeys.v01935, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v01407, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (EN.Certificate.SharedKeys.v02198, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02548, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v02755, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v02769, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (EN.Certificate.SharedKeys.v03081, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 3), (1, 2), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-900401) 16777216, #[(⟨4, 13, 2, 3, #[0, 1, 0, 1]⟩, 1), (⟨4, 13, 2, 3, #[1, 1, 0, 1]⟩, -1), (⟨5, 29, 2, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 59, 3, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 185, 3, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 3, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 187, 3, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00267, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00851, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01267, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01395, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02192, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01935, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02198, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02755, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v03081, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 3), (1, 2), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (10795255) 67108864, #[(⟨4, 13, 2, 3, #[0, 1, 0, 1]⟩, 1), (⟨4, 13, 2, 3, #[0, 1, 1, 1]⟩, -1), (⟨5, 58, 1, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 185, 3, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 220, 2, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 187, 3, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00260, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01060, ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v01395, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v01928, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02192, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v02548, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v02755, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v02769, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (EN.Certificate.SharedKeys.v03081, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨58, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1869461) 67108864, #[(⟨5, 58, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 122, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01066, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03941, ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v04243, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05156, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v05855, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05985, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06282, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08568, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08758, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05465, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06325, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v08290, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (EN.Certificate.SharedKeys.v08795, ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09599, ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09729, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10021, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10201, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨58, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-270655) 4194304, #[(⟨5, 58, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 122, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01071, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03920, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04243, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05099, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05855, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05432, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v06282, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08269, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v08758, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06017, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06325, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v08588, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08795, ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09564, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v09729, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10006, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10201, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨58, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-357071) 8388608, #[(⟨5, 58, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 659, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01065, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04724, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v05099, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05156, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v05855, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07026, ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v08269, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v08568, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08758, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07068, ⟨#[4, 2, 0, 3, 1, 5], #[2, 4, 1, 3, 0, 5]⟩), (EN.Certificate.SharedKeys.v08588, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08290, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (EN.Certificate.SharedKeys.v08795, ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09775, ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩), (EN.Certificate.SharedKeys.v10006, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10021, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10201, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨58, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-6328141) 67108864, #[(⟨5, 58, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 692, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01063, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04985, ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v06017, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05465, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06325, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v07068, ⟨#[4, 2, 0, 3, 1, 5], #[2, 4, 1, 3, 0, 5]⟩), (EN.Certificate.SharedKeys.v08588, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08290, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (EN.Certificate.SharedKeys.v08795, ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09505, ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩), (EN.Certificate.SharedKeys.v09564, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v09599, ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09729, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09775, ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩), (EN.Certificate.SharedKeys.v10006, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10021, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10201, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨58, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1992889) 16777216, #[(⟨5, 58, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 692, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 760, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01064, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04952, ⟨#[1, 3, 2, 0, 4, 5], #[3, 0, 2, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v05432, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05985, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06282, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v07026, ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v08269, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v08568, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08758, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09505, ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩), (EN.Certificate.SharedKeys.v09564, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v09599, ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09729, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09775, ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩), (EN.Certificate.SharedKeys.v10006, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10021, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10201, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-2301) 32768, #[(⟨5, 29, 2, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 2, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 61, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 663, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 663, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00857, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03826, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04046, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04114, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04616, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04804, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05327, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05613, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06546, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04824, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05355, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05641, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06581, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07185, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07555, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07704, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08057, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (615759) 67108864, #[(⟨5, 29, 2, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 2, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 122, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00848, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03940, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04114, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04529, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04616, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05440, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05613, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06294, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06546, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05464, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v05641, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06329, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06581, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07620, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07704, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07857, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08057, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (7516253) 67108864, #[(⟨5, 29, 2, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 2, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 121, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 123, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 633, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 954, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00852, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03895, ⟨#[1, 0, 4, 2, 3, 5], #[1, 0, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v04046, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04529, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04616, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05032, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05327, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v06294, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06546, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05052, ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩), (EN.Certificate.SharedKeys.v05355, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v06329, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06581, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07465, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07555, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07857, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08057, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (4710657) 67108864, #[(⟨5, 29, 2, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 2, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 659, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 663, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 693, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00847, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04723, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v04804, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05032, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05327, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05440, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05613, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06294, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06546, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07067, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07185, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07465, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07555, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07620, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07704, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07857, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08057, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (2249863) 67108864, #[(⟨5, 29, 2, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 2, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 659, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00846, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04734, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v04824, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05052, ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩), (EN.Certificate.SharedKeys.v05355, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05464, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v05641, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06329, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06581, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07067, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07185, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07465, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07555, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07620, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07704, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07857, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08057, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 4 ⟨122, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-6438027) 67108864, #[(⟨6, 122, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 250, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03941, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15970, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16040, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16295, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16475, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16342, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16567, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17689, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17806, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16726, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16945, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18136, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18532, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18236, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18656, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19075, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19575, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16735, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16956, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18141, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18538, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18241, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18662, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19081, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19582, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19383, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19445, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20028, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20098, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20132, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20200, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20270, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20357, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨122, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (398055) 8388608, #[(⟨6, 122, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 498, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03940, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16018, ⟨#[1, 0, 2, 5, 3, 4, 6], #[1, 0, 2, 4, 5, 3, 6]⟩), (EN.Certificate.SharedKeys.v16040, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16423, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16475, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16518, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16567, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17775, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17806, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16900, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16945, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18442, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18532, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18617, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18656, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19520, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19575, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16906, ⟨#[1, 0, 4, 6, 5, 2, 3], #[1, 0, 5, 6, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v16956, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18448, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18538, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18623, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18662, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19527, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19582, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18970, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19445, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20059, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20098, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20161, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20200, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20309, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20357, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨122, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (4899575) 67108864, #[(⟨6, 122, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2417, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03939, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16221, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16295, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16423, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16475, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17659, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17689, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17775, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17806, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18064, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18136, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18442, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18532, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19030, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19075, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19520, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19575, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18069, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18141, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18448, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18538, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19036, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19081, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19527, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19582, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20008, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20028, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20059, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20098, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20231, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20270, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20309, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20357, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows02048
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02064

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨122, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-396695) 8388608, #[(⟨6, 122, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2420, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03938, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16253, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16342, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16518, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16567, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17659, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17689, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17775, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17806, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18204, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18236, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18617, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18656, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19030, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19075, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19520, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19575, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18209, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18241, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18623, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18662, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19036, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19081, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19527, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19582, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20114, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20132, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20161, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20200, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20231, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20270, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20309, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20357, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨122, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-3337947) 67108864, #[(⟨6, 122, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2858, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03937, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16676, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16726, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16900, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16945, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18064, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18136, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18442, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18532, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18204, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18236, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18617, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18656, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19030, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19075, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19520, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19575, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18922, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19383, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v18970, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19445, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20008, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20028, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20059, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20098, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20114, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20132, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20161, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20200, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20231, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20270, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20309, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20357, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨122, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-178177) 16777216, #[(⟨6, 122, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2858, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03936, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16685, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16735, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16906, ⟨#[1, 0, 4, 6, 5, 2, 3], #[1, 0, 5, 6, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v16956, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18069, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18141, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18448, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18538, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18209, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18241, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18623, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18662, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19036, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19081, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19527, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19582, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18922, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19383, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v18970, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19445, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20008, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20028, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20059, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20098, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20114, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20132, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20161, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20200, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20231, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20270, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20309, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20357, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 3 ⟨58, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-9132547) 33554432, #[(⟨5, 58, 3, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 3, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 122, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01105, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03948, ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v04254, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05163, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v05873, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06010, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06317, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08594, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08800, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05458, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06318, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v08295, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (EN.Certificate.SharedKeys.v08802, ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09592, ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09742, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10028, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10214, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨58, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-2229809) 8388608, #[(⟨5, 58, 3, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 3, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 122, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01106, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v03947, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04254, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05162, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05873, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05457, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v06317, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08293, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v08800, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06011, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06318, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v08595, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08802, ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09590, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v09742, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10027, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10214, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨58, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-8650639) 33554432, #[(⟨5, 58, 3, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 3, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 659, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01104, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04749, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v05162, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05163, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v05873, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07086, ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v08293, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v08594, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08800, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07088, ⟨#[4, 2, 0, 3, 1, 5], #[2, 4, 1, 3, 0, 5]⟩), (EN.Certificate.SharedKeys.v08595, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08295, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (EN.Certificate.SharedKeys.v08802, ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09797, ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩), (EN.Certificate.SharedKeys.v10027, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10028, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10214, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨58, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-15734093) 67108864, #[(⟨5, 58, 3, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 3, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 692, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01102, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04959, ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩), (EN.Certificate.SharedKeys.v06011, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05458, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06318, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v07088, ⟨#[4, 2, 0, 3, 1, 5], #[2, 4, 1, 3, 0, 5]⟩), (EN.Certificate.SharedKeys.v08595, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08295, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (EN.Certificate.SharedKeys.v08802, ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09503, ⟨#[3, 4, 2, 0, 1, 5], #[3, 4, 2, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v09590, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v09592, ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09742, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09797, ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩), (EN.Certificate.SharedKeys.v10027, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10028, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10214, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨58, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-19541445) 67108864, #[(⟨5, 58, 3, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 3, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 692, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 760, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01103, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04957, ⟨#[1, 3, 2, 0, 4, 5], #[3, 0, 2, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v05457, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v06010, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06317, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v07086, ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v08293, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v08594, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08800, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09503, ⟨#[3, 4, 2, 0, 1, 5], #[3, 4, 2, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v09590, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v09592, ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09742, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09797, ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩), (EN.Certificate.SharedKeys.v10027, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10028, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10214, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 4 ⟨122, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (4817573) 67108864, #[(⟨6, 122, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 250, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03948, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15971, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16041, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16296, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16476, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16341, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16566, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17690, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17807, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16727, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16946, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18137, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18533, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18235, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18655, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19076, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19576, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16736, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16957, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18142, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18539, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18240, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18661, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19082, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19583, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19388, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19450, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20029, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20099, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20131, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20201, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20271, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20358, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨122, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (4538825) 33554432, #[(⟨6, 122, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 498, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03947, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16021, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16041, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16425, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16476, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16517, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16566, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17776, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17807, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16901, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16946, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18443, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18533, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18616, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18655, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19521, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19576, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16909, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16957, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18449, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18539, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18622, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18661, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19528, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19583, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18974, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19450, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20060, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20099, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20162, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20201, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20310, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20358, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨122, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (1350383) 67108864, #[(⟨6, 122, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2417, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03946, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16223, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16296, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16425, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16476, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17660, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17690, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17776, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17807, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18065, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18137, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18443, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18533, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19031, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19076, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19521, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19576, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18070, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18142, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18449, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18539, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19037, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19082, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19528, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19583, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20009, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20029, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20060, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20099, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20232, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20271, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20310, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20358, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨122, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (2898595) 67108864, #[(⟨6, 122, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2420, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03945, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16251, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16341, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16517, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16566, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17660, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17690, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17776, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17807, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18203, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18235, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18616, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18655, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19031, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19076, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19521, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19576, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18208, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18240, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18622, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18661, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19037, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19082, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19528, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19583, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20113, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20131, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20162, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20201, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20232, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20271, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20310, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20358, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨122, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-11837871) 67108864, #[(⟨6, 122, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2858, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03944, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16677, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16727, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16901, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16946, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18065, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18137, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18443, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18533, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18203, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18235, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18616, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18655, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19031, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19076, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19521, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19576, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18926, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19388, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v18974, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19450, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20009, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20029, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20060, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20099, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20113, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20131, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20162, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20201, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20232, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20271, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20310, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20358, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨122, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (9458395) 67108864, #[(⟨6, 122, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2858, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03943, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16686, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16736, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16909, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16957, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18070, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18142, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18449, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18539, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18208, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18240, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18622, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18661, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19037, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19082, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19528, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19583, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18926, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19388, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v18974, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19450, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20009, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20029, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20060, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20099, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20113, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20131, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20162, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20201, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20232, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20271, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20310, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20358, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowDirectOK pattern13 sizeOK13 5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 0 ⟨1, (0, 1), (0, 1), #[1, 1]⟩
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-7124639) 67108864, #[(⟨2, 1, 0, 0, #[1, 1]⟩, 1), (⟨2, 1, 0, 0, #[1, 2]⟩, -1), (⟨3, 3, 0, 0, #[1, 1, 0]⟩, -1), (⟨3, 7, 0, 0, #[1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00007, ⟨#[1, 0], #[1, 0]⟩), (EN.Certificate.SharedKeys.v00031, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00084, ⟨#[0, 1, 2], #[0, 1, 2]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowDirectOK pattern14 sizeOK14 0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-7124639) 67108864, #[(⟨2, 1, 0, 0, #[1, 1]⟩, 1), (⟨2, 1, 0, 0, #[1, 2]⟩, -1), (⟨3, 3, 0, 0, #[1, 1, 0]⟩, -1), (⟨3, 7, 0, 0, #[1, 1, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows02064
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02080

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 1, 2]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-481889) 16777216, #[(⟨3, 3, 0, 0, #[0, 1, 2]⟩, 1), (⟨3, 3, 0, 0, #[0, 1, 3]⟩, -1), (⟨4, 13, 2, 2, #[0, 2, 0, 1]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 2]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 2, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 2]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00020, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00232, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v00406, ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩), (EN.Certificate.SharedKeys.v00476, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (EN.Certificate.SharedKeys.v00581, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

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
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 1, 2]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (1846933) 67108864, #[(⟨3, 3, 0, 0, #[0, 1, 2]⟩, 1), (⟨3, 3, 0, 0, #[0, 2, 2]⟩, -1), (⟨4, 13, 0, 0, #[0, 1, 0, 2]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 2]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 0, 2]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 2]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00023, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00169, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00281, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00476, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (EN.Certificate.SharedKeys.v00581, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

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
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 1, 2]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-2224939) 33554432, #[(⟨3, 3, 0, 0, #[0, 1, 2]⟩, 1), (⟨3, 3, 0, 0, #[1, 1, 2]⟩, -1), (⟨4, 7, 0, 0, #[0, 1, 0, 2]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 2, 1]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 0, 2]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 2]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00033, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00121, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00281, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00406, ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩), (EN.Certificate.SharedKeys.v00581, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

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
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 1, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1650895) 16777216, #[(⟨3, 3, 0, 0, #[0, 1, 0]⟩, 1), (⟨3, 3, 0, 0, #[1, 1, 0]⟩, -1), (⟨4, 7, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00031, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00119, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00279, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00399, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v00579, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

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
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 1, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1477135) 67108864, #[(⟨3, 3, 0, 0, #[0, 1, 0]⟩, 1), (⟨3, 3, 0, 0, #[0, 2, 0]⟩, -1), (⟨4, 13, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00021, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00167, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00279, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00474, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (EN.Certificate.SharedKeys.v00579, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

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
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 1, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-2215083) 33554432, #[(⟨3, 3, 0, 0, #[0, 1, 0]⟩, 1), (⟨3, 3, 0, 0, #[0, 1, 1]⟩, -1), (⟨4, 13, 2, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00018, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00216, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v00399, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v00474, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (EN.Certificate.SharedKeys.v00579, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1674313) 67108864, #[(⟨4, 13, 0, 0, #[0, 0, 0, 2]⟩, 1), (⟨4, 13, 0, 0, #[0, 0, 0, 3]⟩, -1), (⟨5, 58, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00164, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01011, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (EN.Certificate.SharedKeys.v01837, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v01286, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (EN.Certificate.SharedKeys.v02033, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02515, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v02622, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v02629, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (EN.Certificate.SharedKeys.v03023, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-222649) 16777216, #[(⟨4, 13, 0, 0, #[0, 0, 0, 2]⟩, 1), (⟨4, 13, 0, 0, #[0, 1, 0, 2]⟩, -1), (⟨5, 29, 0, 0, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 185, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00169, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00755, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v01109, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01834, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02030, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01286, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (EN.Certificate.SharedKeys.v02033, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02629, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (EN.Certificate.SharedKeys.v03023, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (547983) 67108864, #[(⟨4, 13, 0, 0, #[0, 0, 0, 2]⟩, 1), (⟨4, 13, 0, 0, #[0, 1, 2, 0]⟩, -1), (⟨5, 29, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 185, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 59, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00172, ⟨#[1, 0, 3, 2], #[1, 0, 3, 2]⟩), (EN.Certificate.SharedKeys.v00751, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v01109, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01274, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02030, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01837, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02033, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02622, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v03023, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1772723) 67108864, #[(⟨4, 13, 0, 0, #[0, 0, 0, 2]⟩, 1), (⟨4, 13, 0, 0, #[0, 0, 1, 2]⟩, -1), (⟨5, 58, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 185, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00166, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00999, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v01274, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v01834, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02030, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v02515, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v02622, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v02629, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (EN.Certificate.SharedKeys.v03023, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (2070579) 67108864, #[(⟨4, 13, 2, 2, #[0, 1, 0, 1]⟩, 1), (⟨4, 13, 2, 2, #[0, 2, 0, 1]⟩, -1), (⟨5, 29, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 187, 5, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00232, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00873, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v01249, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01909, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02156, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01428, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (EN.Certificate.SharedKeys.v02256, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02781, ⟨#[2, 1, 4, 3, 0], #[4, 1, 0, 3, 2]⟩), (EN.Certificate.SharedKeys.v03062, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1406213) 67108864, #[(⟨4, 13, 2, 2, #[0, 1, 0, 1]⟩, 1), (⟨4, 13, 2, 2, #[0, 1, 0, 2]⟩, -1), (⟨5, 58, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00227, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01016, ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩), (EN.Certificate.SharedKeys.v01972, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v01428, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (EN.Certificate.SharedKeys.v02256, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02517, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v02721, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v02781, ⟨#[2, 1, 4, 3, 0], #[4, 1, 0, 3, 2]⟩), (EN.Certificate.SharedKeys.v03062, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1263469) 33554432, #[(⟨4, 13, 2, 2, #[0, 1, 0, 1]⟩, 1), (⟨4, 13, 2, 2, #[1, 1, 0, 1]⟩, -1), (⟨5, 29, 2, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 185, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00242, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00814, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01249, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01376, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v02156, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01972, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02256, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02721, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v03062, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (825487) 67108864, #[(⟨4, 13, 2, 2, #[0, 1, 0, 1]⟩, 1), (⟨4, 13, 2, 2, #[0, 1, 1, 1]⟩, -1), (⟨5, 58, 3, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 185, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00229, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01080, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v01376, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v01909, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02156, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v02517, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v02721, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v02781, ⟨#[2, 1, 4, 3, 0], #[4, 1, 0, 3, 2]⟩), (EN.Certificate.SharedKeys.v03062, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨58, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-3185795) 67108864, #[(⟨5, 58, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 122, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01011, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03954, ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v04214, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05177, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v05826, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05972, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06261, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08542, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08716, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05484, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06388, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v08319, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (EN.Certificate.SharedKeys.v08893, ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09605, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09710, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10035, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10182, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨58, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (1369789) 67108864, #[(⟨5, 58, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 122, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01016, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03901, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04214, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05071, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05826, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05413, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v06261, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08229, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v08716, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06056, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06388, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v08622, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08893, ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09538, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v09710, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09985, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10182, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows02080
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02096

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-18521) 8388608, #[(⟨5, 58, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 659, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01010, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04698, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v05071, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05177, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v05826, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07012, ⟨#[2, 5, 0, 1, 3, 4], #[2, 3, 0, 4, 5, 1]⟩), (EN.Certificate.SharedKeys.v08229, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v08542, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08716, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07041, ⟨#[4, 2, 0, 3, 1, 5], #[2, 4, 1, 3, 0, 5]⟩), (EN.Certificate.SharedKeys.v08622, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08319, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (EN.Certificate.SharedKeys.v08893, ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09759, ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩), (EN.Certificate.SharedKeys.v09985, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10035, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10182, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨58, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (551031) 33554432, #[(⟨5, 58, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 692, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01008, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04989, ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩), (EN.Certificate.SharedKeys.v06056, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05484, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06388, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v07041, ⟨#[4, 2, 0, 3, 1, 5], #[2, 4, 1, 3, 0, 5]⟩), (EN.Certificate.SharedKeys.v08622, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08319, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (EN.Certificate.SharedKeys.v08893, ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09493, ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩), (EN.Certificate.SharedKeys.v09538, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v09605, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09710, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09759, ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩), (EN.Certificate.SharedKeys.v09985, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10035, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10182, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨58, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1210797) 33554432, #[(⟨5, 58, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 1, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 692, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01009, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04940, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05413, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05972, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06261, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v07012, ⟨#[2, 5, 0, 1, 3, 4], #[2, 3, 0, 4, 5, 1]⟩), (EN.Certificate.SharedKeys.v08229, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v08542, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08716, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09493, ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩), (EN.Certificate.SharedKeys.v09538, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v09605, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09710, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09759, ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩), (EN.Certificate.SharedKeys.v09985, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10035, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10182, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-696439) 8388608, #[(⟨5, 29, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 61, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 663, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 701, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 695, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 763, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 923, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00873, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03831, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04064, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04120, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04633, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04836, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05390, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05683, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06651, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04836, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05390, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05683, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06651, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07211, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07561, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07709, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08063, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (612991) 67108864, #[(⟨5, 29, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 122, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 701, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 762, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 763, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 956, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00866, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03953, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04120, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04541, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04633, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05483, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05683, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06399, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06651, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05483, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v05683, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06399, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06651, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07625, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07709, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07863, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08063, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-51765) 2097152, #[(⟨5, 29, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 121, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 123, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 633, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 695, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 762, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 763, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 954, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00869, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03884, ⟨#[1, 0, 4, 2, 3, 5], #[1, 0, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v04064, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04541, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04633, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05045, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v05390, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v06399, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06651, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05045, ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩), (EN.Certificate.SharedKeys.v05390, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v06399, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06651, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07471, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07561, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07863, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08063, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (1183645) 33554432, #[(⟨5, 29, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 659, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 954, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00865, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04741, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v04836, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05045, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v05390, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05483, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05683, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06399, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06651, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07093, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07211, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07471, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07561, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07625, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07709, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07863, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08063, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowDirectOK pattern6 sizeOK6 3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (1183645) 33554432, #[(⟨5, 29, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 659, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 954, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨122, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-3514059) 33554432, #[(⟨6, 122, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 250, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2926, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6830, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6894, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6841, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7093, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7152, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03954, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15972, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16042, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16298, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16478, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16345, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16576, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17694, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17820, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16738, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16963, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18145, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18547, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18251, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18677, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19095, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19602, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16738, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16963, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18145, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18547, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18251, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18677, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19095, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19602, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19380, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19442, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20030, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20100, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20133, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20202, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20272, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20359, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨122, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1404405) 33554432, #[(⟨6, 122, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 498, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2926, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6892, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6894, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6904, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7090, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03953, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16015, ⟨#[1, 0, 2, 5, 3, 4, 6], #[1, 0, 2, 4, 5, 3, 6]⟩), (EN.Certificate.SharedKeys.v16042, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16427, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16478, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16524, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16576, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17780, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17820, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16903, ⟨#[1, 0, 4, 6, 2, 5, 3], #[1, 0, 4, 6, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v16963, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18457, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18547, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18631, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18677, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19547, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19602, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16903, ⟨#[1, 0, 4, 6, 5, 2, 3], #[1, 0, 5, 6, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v16963, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18457, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18547, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18631, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18677, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19547, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19602, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18968, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19442, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20061, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20100, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20163, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20202, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20311, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20359, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨122, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (4517469) 67108864, #[(⟨6, 122, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2417, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6830, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6892, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6894, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7092, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7093, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7860, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03952, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16224, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16298, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16427, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16478, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17661, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17694, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17780, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17820, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18073, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18145, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18457, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18547, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19050, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19095, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19547, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19602, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18073, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18145, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18457, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18547, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19050, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19095, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19547, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19602, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20010, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20030, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20061, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20100, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20233, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20272, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20311, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20359, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨122, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-473701) 33554432, #[(⟨6, 122, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2420, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6841, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6904, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7092, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7093, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7864, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03951, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16259, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16345, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16524, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16576, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17661, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17694, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17780, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17820, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18214, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18251, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18631, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18677, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19050, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19095, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19547, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19602, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18214, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18251, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18631, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18677, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19050, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19095, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19547, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19602, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20115, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20133, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20163, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20202, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20233, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20272, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20311, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20359, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨122, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-308265) 33554432, #[(⟨6, 122, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2858, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03950, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16688, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16738, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16903, ⟨#[1, 0, 4, 6, 2, 5, 3], #[1, 0, 4, 6, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v16963, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18073, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18145, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18457, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18547, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18214, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18251, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18631, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18677, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19050, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19095, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19547, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19602, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18920, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19380, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v18968, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19442, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20010, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20030, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20061, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20100, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20115, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20133, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20163, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20202, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20233, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20272, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20311, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20359, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowDirectOK pattern12 sizeOK12 4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-308265) 33554432, #[(⟨6, 122, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2858, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[0, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-13642501) 67108864, #[(⟨3, 3, 0, 1, #[0, 0, 1]⟩, 1), (⟨3, 3, 0, 1, #[1, 0, 1]⟩, -1), (⟨4, 7, 0, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 15, 0, 2, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00057, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00141, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00329, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00338, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v00611, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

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
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[0, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-7297) 262144, #[(⟨3, 3, 0, 1, #[0, 0, 1]⟩, 1), (⟨3, 3, 0, 1, #[0, 0, 2]⟩, -1), (⟨4, 13, 0, 2, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[0, 1, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00049, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00190, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v00338, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v00490, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (EN.Certificate.SharedKeys.v00611, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows02096
end
