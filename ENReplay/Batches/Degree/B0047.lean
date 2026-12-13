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
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows03008

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 3), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-521261) 67108864, #[(⟨4, 31, 1, 4, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 4, #[1, 2, 0, 0]⟩, -1), (⟨5, 63, 1, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 223, 0, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 6, #[1, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00676, ⟨#[1, 0, 3, 2], #[1, 0, 3, 2]⟩), (EN.Certificate.SharedKeys.v01618, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01831, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v02921, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v03441, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02976, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v03441, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03599, ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v03758, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨31, (0, 2), (1, 3), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1092343) 33554432, #[(⟨4, 31, 1, 4, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 4, #[1, 1, 0, 1]⟩, -1), (⟨5, 187, 0, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 495, 0, 7, #[1, 0, 0, 1, 0]⟩, -2), (⟨5, 511, 2, 6, #[1, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00675, ⟨#[1, 0, 3, 2], #[1, 0, 3, 2]⟩), (EN.Certificate.SharedKeys.v02141, ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v02921, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v02976, ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩), (EN.Certificate.SharedKeys.v03441, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v03169, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v03599, ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v03599, ⟨#[3, 0, 2, 1, 4], #[1, 3, 2, 0, 4]⟩), (EN.Certificate.SharedKeys.v03758, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨31, (0, 2), (1, 3), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1092343) 33554432, #[(⟨4, 31, 1, 4, #[1, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 4, #[1, 1, 0, 1]⟩, -1), (⟨5, 187, 0, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 495, 0, 7, #[1, 0, 0, 1, 0]⟩, -2), (⟨5, 511, 2, 6, #[1, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00675, ⟨#[1, 0, 3, 2], #[1, 0, 3, 2]⟩), (EN.Certificate.SharedKeys.v02141, ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v02921, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v02976, ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩), (EN.Certificate.SharedKeys.v03441, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v03169, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v03599, ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v03599, ⟨#[3, 0, 2, 1, 4], #[1, 3, 2, 0, 4]⟩), (EN.Certificate.SharedKeys.v03758, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨63, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1226485) 67108864, #[(⟨5, 63, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01613, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04300, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v04423, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06499, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06901, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06527, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06927, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v09256, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09437, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07699, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v08013, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10514, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10823, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10598, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10862, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11574, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11729, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨63, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-466579) 33554432, #[(⟨5, 63, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01618, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04178, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04423, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05737, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06901, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05763, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v06927, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08510, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v09437, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07377, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v08013, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10136, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10823, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10168, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10862, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11392, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11729, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨63, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1149557) 33554432, #[(⟨5, 63, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 695, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01611, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05322, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05763, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v06527, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06927, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08381, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v08510, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v09256, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09437, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09958, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10168, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10598, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10862, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11167, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11392, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11574, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11729, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨63, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-204643) 16777216, #[(⟨5, 63, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01612, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05259, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05737, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06499, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06901, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08381, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v08510, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v09256, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09437, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09888, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10136, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10514, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10823, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11167, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11392, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11574, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11729, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨63, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-832177) 33554432, #[(⟨5, 63, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 923, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01610, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07180, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07377, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07699, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v08013, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09888, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10136, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10514, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10823, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09958, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10168, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10598, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10862, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11167, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11392, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11574, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11729, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 4 ⟨247, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (328937) 33554432, #[(⟨6, 247, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3065, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04300, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v16055, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16104, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16983, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17265, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16995, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17265, ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18903, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19371, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17153, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17373, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19167, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19687, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19172, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19693, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20869, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21009, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17307, ⟨#[1, 0, 5, 4, 6, 2, 3], #[1, 0, 5, 6, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v17373, ⟨#[1, 0, 5, 4, 6, 3, 2], #[1, 0, 6, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v19572, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19693, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19566, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19687, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20966, ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v21009, ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v20191, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20458, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21146, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21269, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21152, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21269, ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v21342, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21382, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨247, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (328937) 33554432, #[(⟨6, 247, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04300, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v16055, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16104, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16983, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17265, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16995, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17265, ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18903, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19371, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17153, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17373, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19167, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19687, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19172, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19693, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20869, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21009, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17307, ⟨#[1, 0, 5, 4, 6, 2, 3], #[1, 0, 5, 6, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v17373, ⟨#[1, 0, 5, 4, 6, 3, 2], #[1, 0, 6, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v19572, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19693, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19566, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19687, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20966, ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v21009, ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v20191, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20458, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21146, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21269, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21152, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21269, ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v21342, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21382, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨247, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-20917) 4194304, #[(⟨6, 247, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2923, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15343, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7093, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04299, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v16884, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16983, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16995, ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17265, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18850, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18903, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18903, ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19371, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19067, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19167, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19566, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19687, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v20834, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20869, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20966, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21009, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19072, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19572, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19172, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19693, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20834, ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v20966, ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v20869, ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v21009, ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v21111, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21146, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21152, ⟨#[2, 0, 3, 5, 6, 4, 1], #[1, 6, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v21269, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21296, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21342, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21342, ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v21382, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨247, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-20917) 4194304, #[(⟨6, 247, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2923, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15343, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7093, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04299, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v16884, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16983, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16995, ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17265, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18850, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18903, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18903, ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19371, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19067, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19167, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19566, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19687, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v20834, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20869, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20966, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21009, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19072, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19572, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19172, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19693, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20834, ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v20966, ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v20869, ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v21009, ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v21111, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21146, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21152, ⟨#[2, 0, 3, 5, 6, 4, 1], #[1, 6, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v21269, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21296, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21342, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21342, ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v21382, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨247, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (22697) 33554432, #[(⟨6, 247, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2937, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7931, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04298, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v17043, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17153, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17307, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17373, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19067, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19167, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19566, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19687, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19072, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19172, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19572, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19693, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20834, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20869, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20966, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21009, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20130, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20191, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20191, ⟨#[1, 0, 6, 5, 4, 3, 2], #[1, 0, 6, 5, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v20458, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21111, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21146, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21152, ⟨#[2, 0, 3, 5, 6, 4, 1], #[1, 6, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v21269, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21111, ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v21152, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21146, ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v21269, ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v21296, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21342, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21342, ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v21382, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨247, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (22697) 33554432, #[(⟨6, 247, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2937, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7931, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04298, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v17043, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17153, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17307, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17373, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19067, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19167, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19566, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19687, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19072, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19172, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19572, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19693, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20834, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20869, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20966, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21009, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20130, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20191, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20191, ⟨#[1, 0, 6, 5, 4, 3, 2], #[1, 0, 6, 5, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v20458, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21111, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21146, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21152, ⟨#[2, 0, 3, 5, 6, 4, 1], #[1, 6, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v21269, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21111, ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v21152, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21146, ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v21269, ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v21296, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21342, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21342, ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v21382, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 3 ⟨63, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-654367) 33554432, #[(⟨5, 63, 3, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01650, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04307, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04434, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06562, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06952, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06576, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06958, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v09289, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09454, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07670, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v07973, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10556, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10849, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10563, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10856, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11592, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11747, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨63, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (450571) 16777216, #[(⟨5, 63, 3, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01655, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04196, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04434, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05788, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06952, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05795, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06958, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08521, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v09454, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07348, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07973, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10155, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10849, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10162, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10856, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11418, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11747, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows03008
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03024

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-2157287) 67108864, #[(⟨5, 63, 3, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 695, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01649, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05350, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05788, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06562, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06952, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08427, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v08521, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v09289, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09454, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09923, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10155, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10556, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10849, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11193, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11418, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11592, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11747, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨63, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1256343) 67108864, #[(⟨5, 63, 3, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 695, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01648, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05364, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05795, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06576, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06958, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08427, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v08521, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v09289, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09454, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09930, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10162, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10563, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10856, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11193, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11418, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11592, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11747, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨63, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (48719) 16777216, #[(⟨5, 63, 3, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 923, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01647, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07147, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07348, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07670, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v07973, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09923, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10155, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10556, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10849, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09930, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10162, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10563, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10856, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11193, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11418, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11592, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11747, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 4 ⟨247, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (1179413) 67108864, #[(⟨6, 247, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04307, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16056, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16105, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16984, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17266, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16997, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17271, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18904, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19372, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17151, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17371, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19166, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19686, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19173, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19694, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20870, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21010, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17311, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17378, ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v19579, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19700, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19581, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19702, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20973, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21013, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20189, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20452, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v21145, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21268, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21153, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21273, ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v21343, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21383, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨247, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (223157) 67108864, #[(⟨6, 247, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04306, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16059, ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩), (EN.Certificate.SharedKeys.v16105, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17000, ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17266, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17001, ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v17271, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18908, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19372, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17305, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17371, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19565, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19686, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19573, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19694, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20967, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21010, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17157, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17378, ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v19178, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19700, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19180, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19702, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20872, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21013, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20184, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v20452, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v21149, ⟨#[1, 0, 3, 6, 5, 4, 2], #[1, 0, 6, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v21268, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21151, ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v21273, ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v21345, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21383, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨247, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-9257) 1048576, #[(⟨6, 247, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2923, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04305, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16885, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16984, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17000, ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17266, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18851, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18904, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18908, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19372, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19066, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19166, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19565, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19686, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v20835, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20870, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20967, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21010, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19078, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19579, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19178, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19700, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20840, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20973, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20872, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21013, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21110, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21145, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21149, ⟨#[1, 0, 3, 6, 5, 4, 2], #[1, 0, 6, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v21268, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21297, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21343, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21345, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21383, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨247, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-139899) 8388608, #[(⟨6, 247, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2923, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04304, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16890, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16997, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17001, ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v17271, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18851, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18904, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18908, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19372, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19073, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19173, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19573, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19694, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20835, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20870, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20967, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21010, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19080, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19581, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19180, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19702, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20840, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20973, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20872, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21013, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21118, ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v21153, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21151, ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v21273, ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v21297, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21343, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21345, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21383, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨247, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (2309947) 67108864, #[(⟨6, 247, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2937, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04303, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17041, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17151, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17305, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17371, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19066, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19166, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19565, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19686, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19073, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19173, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19573, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19694, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20835, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20870, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20967, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21010, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20124, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v20189, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20184, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v20452, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v21110, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21145, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21149, ⟨#[1, 0, 3, 6, 5, 4, 2], #[1, 0, 6, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v21268, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21118, ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v21153, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21151, ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v21273, ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v21297, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21343, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21345, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21383, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨247, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (933447) 33554432, #[(⟨6, 247, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2937, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04302, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17047, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17311, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17157, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17378, ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v19078, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19579, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19178, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19700, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19080, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19581, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19180, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19702, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20840, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20973, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20872, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21013, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20124, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v20189, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20184, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v20452, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v21110, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21145, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21149, ⟨#[1, 0, 3, 6, 5, 4, 2], #[1, 0, 6, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v21268, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21118, ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v21153, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21151, ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v21273, ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v21297, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21343, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21345, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21383, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 3 ⟨63, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (10121) 67108864, #[(⟨5, 63, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 767, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1759, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01634, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04184, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04428, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05783, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06945, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05783, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v06945, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08516, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v09442, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07329, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07953, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10143, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10830, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10143, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10830, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11398, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11735, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨63, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-2794307) 67108864, #[(⟨5, 63, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 247, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1789, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01630, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04312, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v04428, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06555, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06945, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06555, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06945, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v09276, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09442, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07652, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v07953, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10535, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10830, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10535, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10830, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11580, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11735, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨63, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (4441) 4194304, #[(⟨5, 63, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1759, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01629, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05343, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05783, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06555, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06945, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08421, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v08516, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v09276, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09442, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09909, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10143, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10535, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10830, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11173, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11398, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11580, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11735, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowDirectOK pattern11 sizeOK11 2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (4441) 4194304, #[(⟨5, 63, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1759, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-425159) 33554432, #[(⟨5, 63, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 923, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01628, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07133, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07329, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07652, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v07953, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09909, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10143, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10535, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10830, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09909, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10143, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10535, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10830, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11173, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11398, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11580, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11735, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 4 ⟨247, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-546763) 67108864, #[(⟨6, 247, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7087, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04313, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16057, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16106, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16999, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17273, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16999, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17273, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18907, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19375, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17155, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17375, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19177, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19698, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19177, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19698, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20871, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21011, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17313, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17384, ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v19595, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19716, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19595, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19716, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20988, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21024, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20181, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20449, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21147, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21270, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21147, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21270, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21344, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21384, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨247, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-48791) 33554432, #[(⟨6, 247, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7087, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04312, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16064, ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩), (EN.Certificate.SharedKeys.v16106, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17011, ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17273, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17011, ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v17273, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18916, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19375, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17309, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17375, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19577, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19698, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19577, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19698, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20971, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21011, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17159, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17384, ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v19188, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19716, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19188, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19716, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20880, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21024, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20194, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v20449, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21161, ⟨#[1, 0, 3, 6, 5, 4, 2], #[1, 0, 6, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v21270, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21161, ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v21270, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21350, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21384, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows03024
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03040

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨247, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (132103) 16777216, #[(⟨6, 247, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04311, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16892, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16999, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17011, ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17273, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18854, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18907, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18916, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19375, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19077, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19177, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19577, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19698, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v20839, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20871, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20971, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21011, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19088, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19595, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19188, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19716, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20850, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20988, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20880, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21024, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21115, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21147, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21161, ⟨#[1, 0, 3, 6, 5, 4, 2], #[1, 0, 6, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v21270, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21298, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21344, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21350, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21384, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowDirectOK pattern0 sizeOK0 2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (132103) 16777216, #[(⟨6, 247, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨247, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-433809) 33554432, #[(⟨6, 247, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2937, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04310, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17045, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17155, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17309, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17375, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19077, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19177, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19577, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19698, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19077, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19177, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19577, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19698, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20839, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20871, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20971, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21011, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20121, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20181, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20194, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v20449, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21115, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21147, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21161, ⟨#[1, 0, 3, 6, 5, 4, 2], #[1, 0, 6, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v21270, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21115, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21147, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21161, ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v21270, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21298, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21344, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21350, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21384, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨247, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-457391) 33554432, #[(⟨6, 247, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2937, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04309, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17049, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17313, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17159, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17384, ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v19088, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19595, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19188, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19716, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19088, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19595, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19188, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19716, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20850, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20988, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20880, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21024, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20121, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20181, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20194, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v20449, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21115, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21147, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21161, ⟨#[1, 0, 3, 6, 5, 4, 2], #[1, 0, 6, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v21270, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21115, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21147, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21161, ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v21270, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21298, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21344, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21350, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21384, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨247, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-894571) 67108864, #[(⟨6, 247, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3055, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7087, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 15279, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3065, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04317, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16060, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16107, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17002, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17274, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17002, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17274, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18909, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19376, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17156, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17377, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19179, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19701, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19179, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19701, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20873, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21014, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17310, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17377, ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v19580, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19701, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19580, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19701, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20974, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21014, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20183, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20451, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21150, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21272, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21150, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21272, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21346, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21385, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨247, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-894571) 67108864, #[(⟨6, 247, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1007, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3055, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7087, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 15341, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04317, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16060, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16107, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17002, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17274, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17002, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17274, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18909, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19376, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17156, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17377, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19179, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19701, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19179, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19701, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20873, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21014, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17310, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17377, ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v19580, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19701, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19580, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19701, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20974, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21014, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20183, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20451, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21150, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21272, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21150, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21272, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21346, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21385, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨247, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-2238035) 33554432, #[(⟨6, 247, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2923, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3055, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15343, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04316, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v16893, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17002, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17002, ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17274, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18855, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18909, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18909, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19376, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19079, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19179, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19580, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19701, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v20841, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20873, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20974, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21014, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19079, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19580, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19179, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19701, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20841, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20974, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20873, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21014, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21117, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21150, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21150, ⟨#[1, 0, 3, 6, 5, 4, 2], #[1, 0, 6, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v21272, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21299, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21346, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21346, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21385, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowDirectOK pattern6 sizeOK6 2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-2238035) 33554432, #[(⟨6, 247, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2923, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3055, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7085, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15341, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15343, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15863, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨247, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (545953) 33554432, #[(⟨6, 247, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2937, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7931, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 15863, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04315, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17046, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17156, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17310, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17377, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19079, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19179, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19580, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19701, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19079, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19179, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19580, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19701, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20841, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20873, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20974, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21014, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20123, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20183, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20183, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v20451, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21117, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21150, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21150, ⟨#[1, 0, 3, 6, 5, 4, 2], #[1, 0, 6, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v21272, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21117, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21150, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21150, ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v21272, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21299, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21346, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21346, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21385, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨247, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (545953) 33554432, #[(⟨6, 247, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 247, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2937, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7931, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15799, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 15863, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04315, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17046, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17156, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17310, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17377, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19079, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19179, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19580, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19701, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19079, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19179, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19580, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19701, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20841, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20873, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20974, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21014, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20123, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20183, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20183, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v20451, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21117, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21150, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21150, ⟨#[1, 0, 3, 6, 5, 4, 2], #[1, 0, 6, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v21272, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21117, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21150, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21150, ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v21272, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21299, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21346, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21346, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21385, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1615055) 33554432, #[(⟨5, 126, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01709, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04323, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04452, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v07716, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08072, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07787, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08112, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v11121, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11531, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07787, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v08112, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v11121, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11531, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11175, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11582, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11792, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11886, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-671039) 33554432, #[(⟨5, 126, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01708, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04364, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04452, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v07826, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08072, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07846, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08112, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v11201, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11531, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07846, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v08112, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v11201, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11531, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11234, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11582, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11825, ⟨#[2, 0, 3, 4, 5, 1], #[1, 5, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11886, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (660893) 33554432, #[(⟨5, 126, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 954, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2014, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4060, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01707, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07412, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07716, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07826, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08072, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v10932, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v11121, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11201, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11531, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10932, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v11121, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11201, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11531, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11763, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v11792, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11825, ⟨#[2, 0, 3, 4, 5, 1], #[1, 5, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11886, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-2963293) 67108864, #[(⟨5, 126, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01706, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07444, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v07787, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v07846, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08112, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v10932, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v11121, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11201, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11531, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10961, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11175, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11234, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11582, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11763, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v11792, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11825, ⟨#[2, 0, 3, 4, 5, 1], #[1, 5, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11886, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowDirectOK pattern13 sizeOK13 3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-2963293) 67108864, #[(⟨5, 126, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (845521) 67108864, #[(⟨6, 254, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04323, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16065, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16108, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v17166, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17391, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17179, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17399, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19266, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19810, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17179, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17399, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19266, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19810, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19275, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19820, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20898, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21047, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17488, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17579, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20283, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20559, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20296, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20574, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21195, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21309, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20296, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20574, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21195, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21309, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21205, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21320, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21403, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21468, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows03040
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03056

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1215949472044179416123901766741573135) 48576533260022579878717058408018608128, #[(⟨6, 254, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04322, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16089, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v16108, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v17321, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17391, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17328, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17399, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19726, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19810, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17328, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17399, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19726, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19810, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19736, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19820, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21026, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21047, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17547, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17579, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20463, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20559, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20478, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20574, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21275, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21309, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20478, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20574, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21275, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21309, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21282, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21320, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21434, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21468, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1220151447028433370000229430114839681) 16192177753340859959572352802672869376, #[(⟨6, 254, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2938, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15292, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04321, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17056, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17166, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17321, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17391, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19198, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19266, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19726, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19810, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19198, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19266, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19726, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19810, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v20882, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20898, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21026, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21047, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20205, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20283, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20463, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20559, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v21167, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21195, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21275, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21309, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21167, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21195, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21275, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21309, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21386, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21403, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21434, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21468, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1878151) 67108864, #[(⟨6, 254, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2938, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04320, ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v17062, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17179, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17328, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17399, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19198, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19266, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19726, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19810, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19207, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19275, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19736, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19820, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20882, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20898, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21026, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21047, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20218, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20296, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20478, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20574, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21167, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21195, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21275, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21309, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21173, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21205, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21282, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21320, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21386, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21403, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21434, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21468, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowDirectOK pattern2 sizeOK2 3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1878151) 67108864, #[(⟨6, 254, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2938, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-483670517131574877056673932338378855) 12144133315005644969679264602004652032, #[(⟨6, 254, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3898, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7932, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04319, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17456, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17488, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17547, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17579, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20205, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20283, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20463, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20559, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20218, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20296, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20478, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20574, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21167, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21195, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21275, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21309, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20218, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20296, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20478, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20574, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21167, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21195, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21275, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21309, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21173, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21205, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21282, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21320, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21386, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21403, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21434, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21468, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-417871) 16777216, #[(⟨5, 126, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01725, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04329, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04457, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v07729, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08084, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07729, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08084, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v11127, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11537, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07793, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v08117, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v11134, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11544, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11134, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11544, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11798, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11892, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-5776827) 67108864, #[(⟨5, 126, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01724, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04370, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04457, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v07833, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08084, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07833, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08084, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v11207, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11537, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07852, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v08117, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v11214, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11544, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11214, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11544, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11830, ⟨#[2, 0, 3, 4, 5, 1], #[1, 5, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11892, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1779585) 67108864, #[(⟨5, 126, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 954, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01723, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v07419, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07729, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07833, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08084, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v10938, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11127, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11207, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11537, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10945, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11134, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11214, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11544, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11768, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11798, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11830, ⟨#[2, 0, 3, 4, 5, 1], #[1, 5, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11892, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowDirectOK pattern7 sizeOK7 2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1779585) 67108864, #[(⟨5, 126, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 954, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨126, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-711775) 8388608, #[(⟨5, 126, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4060, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01722, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07450, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07793, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07852, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v08117, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v10945, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11134, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11214, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11544, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10945, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11134, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11214, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11544, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11768, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11798, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11830, ⟨#[2, 0, 3, 4, 5, 1], #[1, 5, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11892, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 4 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (607125) 16777216, #[(⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15293, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04329, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16066, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16109, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v17168, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17393, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17168, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17393, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19267, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19811, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17180, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17400, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19268, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19812, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19268, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19812, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20899, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21048, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17489, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17580, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20285, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20561, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20285, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20561, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21196, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21310, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20297, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20575, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21197, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21311, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21197, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21311, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21404, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21469, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-742492890898164951086163426069176935) 6928187166872959493434445777785061376, #[(⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15356, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04328, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16090, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v16109, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v17322, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17393, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17322, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17393, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19727, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19811, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17329, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17400, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19728, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19812, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19728, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19812, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21027, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21048, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17548, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17580, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20465, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20561, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20465, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20561, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21276, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21310, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20479, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20575, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21277, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21311, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21277, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21311, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21435, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21469, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1932533) 67108864, #[(⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2938, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04327, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17057, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17168, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17322, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17393, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19199, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19267, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19727, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19811, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19200, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19268, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19728, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19812, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v20883, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20899, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21027, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21048, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20207, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20285, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20465, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20561, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v21168, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21196, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21276, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21310, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21169, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21197, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21277, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21311, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21387, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21404, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21435, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21469, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowDirectOK pattern12 sizeOK12 2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1932533) 67108864, #[(⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2938, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1037687) 8388608, #[(⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2938, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15292, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04326, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17063, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17180, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17329, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17400, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19200, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19268, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19728, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19812, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19200, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19268, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19728, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19812, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20883, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20899, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21027, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21048, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20219, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20297, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20479, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20575, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21169, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21197, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21277, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21311, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21169, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21197, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21277, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21311, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21387, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21404, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21435, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21469, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-2198969) 67108864, #[(⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3898, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7932, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04325, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17457, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17489, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17548, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17580, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20207, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20285, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20465, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20561, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20207, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20285, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20465, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20561, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21168, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21196, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21276, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21310, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20219, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20297, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20479, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20575, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21169, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21197, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21277, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21311, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21169, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21197, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21277, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21311, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21387, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21404, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21435, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21469, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows03056
end
