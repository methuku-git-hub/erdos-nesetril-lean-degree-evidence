module
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import ENReplay.Keys.P007
public import ENReplay.Keys.P008
public import ENReplay.Keys.P018
public import ENReplay.Keys.P022
public import ENReplay.Keys.P026
public import ENReplay.Keys.P028
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayMin.Minimum2
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import ENReplay.Keys.P000
public import ENReplay.Keys.P001
public import ENReplay.Keys.P002
public import EN.Certificate.ReplaySevenTargets
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part000
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size7Part000
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P029

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows01408

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨511, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-215129) 16777216, #[(⟨5, 511, 2, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 9, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 10, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03719, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v12162, ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v14064, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v14268, ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v15300, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v14268, ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v15300, ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v15406, ⟨#[2, 0, 1, 3, 5, 4], #[1, 2, 0, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v15749, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14345, ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v15515, ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v15652, ⟨#[3, 0, 4, 1, 2, 5], #[1, 3, 4, 0, 2, 5]⟩), (EN.Certificate.SharedKeys.v15838, ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v15652, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15838, ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v15879, ⟨#[2, 0, 1, 4, 5, 3], #[1, 2, 0, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v15916, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨511, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-215129) 16777216, #[(⟨5, 511, 2, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 9, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 10, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03719, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v12162, ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v14064, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v14268, ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v15300, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v14268, ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v15300, ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v15406, ⟨#[2, 0, 1, 3, 5, 4], #[1, 2, 0, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v15749, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14345, ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v15515, ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v15652, ⟨#[3, 0, 4, 1, 2, 5], #[1, 3, 4, 0, 2, 5]⟩), (EN.Certificate.SharedKeys.v15838, ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v15652, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15838, ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v15879, ⟨#[2, 0, 1, 4, 5, 3], #[1, 2, 0, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v15916, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-459185) 33554432, #[(⟨5, 511, 2, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03740, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09425, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11700, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11718, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11933, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14076, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v15314, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v15338, ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v15755, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14202, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v15371, ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v15395, ⟨#[0, 3, 1, 4, 2, 5], #[0, 2, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v15784, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v15533, ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v15848, ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v15861, ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v15920, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-459185) 33554432, #[(⟨5, 511, 2, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03740, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09425, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11700, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11718, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11933, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14076, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v15314, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v15338, ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v15755, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14202, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v15371, ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v15395, ⟨#[0, 3, 1, 4, 2, 5], #[0, 2, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v15784, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v15533, ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v15848, ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v15861, ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v15920, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-2725051) 67108864, #[(⟨5, 511, 2, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03736, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09481, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11718, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11718, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11933, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14248, ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v15338, ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v15338, ⟨#[3, 0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩), (EN.Certificate.SharedKeys.v15755, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14321, ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v15395, ⟨#[0, 3, 1, 4, 2, 5], #[0, 2, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v15395, ⟨#[3, 0, 1, 4, 2, 5], #[1, 2, 4, 0, 3, 5]⟩), (EN.Certificate.SharedKeys.v15784, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v15639, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15861, ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v15861, ⟨#[4, 0, 1, 2, 3, 5], #[1, 2, 3, 4, 0, 5]⟩), (EN.Certificate.SharedKeys.v15920, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1236893) 33554432, #[(⟨5, 511, 2, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03733, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v12143, ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v14076, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v14076, ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v15314, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v14248, ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v15338, ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v15338, ⟨#[3, 0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩), (EN.Certificate.SharedKeys.v15755, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14333, ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v15533, ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v15533, ⟨#[3, 0, 4, 1, 2, 5], #[1, 3, 4, 0, 2, 5]⟩), (EN.Certificate.SharedKeys.v15848, ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v15639, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15861, ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v15861, ⟨#[4, 0, 1, 2, 3, 5], #[1, 2, 3, 4, 0, 5]⟩), (EN.Certificate.SharedKeys.v15920, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-218851) 33554432, #[(⟨5, 511, 2, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03731, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v12229, ⟨#[1, 2, 3, 4, 0, 5], #[4, 0, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14202, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14202, ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v15371, ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14321, ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v15395, ⟨#[0, 3, 1, 4, 2, 5], #[0, 2, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v15395, ⟨#[3, 0, 1, 4, 2, 5], #[1, 2, 4, 0, 3, 5]⟩), (EN.Certificate.SharedKeys.v15784, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v14333, ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v15533, ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v15533, ⟨#[3, 0, 4, 1, 2, 5], #[1, 3, 4, 0, 2, 5]⟩), (EN.Certificate.SharedKeys.v15848, ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v15639, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15861, ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v15861, ⟨#[4, 0, 1, 2, 3, 5], #[1, 2, 3, 4, 0, 5]⟩), (EN.Certificate.SharedKeys.v15920, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨511, (0, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1117513) 33554432, #[(⟨5, 511, 2, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03753, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09432, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11706, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11725, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11938, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14095, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v15324, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v15352, ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v15766, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14183, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v15324, ⟨#[1, 0, 3, 4, 2, 5], #[1, 0, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v15381, ⟨#[0, 3, 1, 4, 2, 5], #[0, 2, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v15766, ⟨#[1, 0, 2, 5, 3, 4], #[1, 0, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v15546, ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v15853, ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v15868, ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v15925, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨511, (0, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1117513) 33554432, #[(⟨5, 511, 2, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03753, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09432, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11706, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11725, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11938, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14095, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v15324, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v15352, ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v15766, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14183, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v15324, ⟨#[1, 0, 3, 4, 2, 5], #[1, 0, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v15381, ⟨#[0, 3, 1, 4, 2, 5], #[0, 2, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v15766, ⟨#[1, 0, 2, 5, 3, 4], #[1, 0, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v15546, ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v15853, ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v15868, ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v15925, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨511, (0, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-2883823) 33554432, #[(⟨5, 511, 2, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4095, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03750, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09487, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11725, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v11725, ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v11938, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14275, ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v15352, ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v15381, ⟨#[3, 0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩), (EN.Certificate.SharedKeys.v15766, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14275, ⟨#[3, 2, 0, 4, 1, 5], #[2, 4, 1, 0, 3, 5]⟩), (EN.Certificate.SharedKeys.v15381, ⟨#[0, 3, 1, 4, 2, 5], #[0, 2, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v15352, ⟨#[3, 0, 1, 4, 2, 5], #[1, 2, 4, 0, 3, 5]⟩), (EN.Certificate.SharedKeys.v15766, ⟨#[1, 0, 2, 5, 3, 4], #[1, 0, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v15658, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15868, ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v15868, ⟨#[4, 0, 1, 3, 2, 5], #[1, 2, 4, 3, 0, 5]⟩), (EN.Certificate.SharedKeys.v15925, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨511, (0, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-167443) 33554432, #[(⟨5, 511, 2, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03747, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v12174, ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v14095, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v14183, ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v15324, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v14275, ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v15352, ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v15381, ⟨#[3, 0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩), (EN.Certificate.SharedKeys.v15766, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14350, ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v15546, ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v15546, ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩), (EN.Certificate.SharedKeys.v15853, ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v15658, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15868, ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v15868, ⟨#[4, 0, 1, 3, 2, 5], #[1, 2, 4, 3, 0, 5]⟩), (EN.Certificate.SharedKeys.v15925, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨511, (0, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-167443) 33554432, #[(⟨5, 511, 2, 6, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03747, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v12174, ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v14095, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v14183, ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v15324, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v14275, ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v15352, ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v15381, ⟨#[3, 0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩), (EN.Certificate.SharedKeys.v15766, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v14350, ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v15546, ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v15546, ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩), (EN.Certificate.SharedKeys.v15853, ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v15658, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15868, ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v15868, ⟨#[4, 0, 1, 3, 2, 5], #[1, 2, 4, 3, 0, 5]⟩), (EN.Certificate.SharedKeys.v15925, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1226247) 33554432, #[(⟨5, 1023, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 16383, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 32767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03763, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v12235, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14399, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14419, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15699, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14419, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v15699, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v15738, ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v15887, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14419, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v15699, ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v15738, ⟨#[0, 3, 1, 4, 2, 5], #[0, 2, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v15887, ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v15738, ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v15887, ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v15911, ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v15929, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 3 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1226247) 33554432, #[(⟨5, 1023, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 16383, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 32767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03763, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v12235, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14399, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14419, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15699, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14419, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v15699, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v15738, ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v15887, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14419, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v15699, ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v15738, ⟨#[0, 3, 1, 4, 2, 5], #[0, 2, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v15887, ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v15738, ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v15887, ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v15911, ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v15929, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 3 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-155755) 67108864, #[(⟨5, 1023, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 32767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03760, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v12271, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14419, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14419, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15699, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14481, ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v15738, ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v15738, ⟨#[3, 0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩), (EN.Certificate.SharedKeys.v15887, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14481, ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v15738, ⟨#[0, 3, 1, 4, 2, 5], #[0, 2, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v15738, ⟨#[3, 0, 1, 4, 2, 5], #[1, 2, 4, 0, 3, 5]⟩), (EN.Certificate.SharedKeys.v15887, ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v15794, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15911, ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v15911, ⟨#[4, 0, 1, 2, 3, 5], #[1, 2, 3, 4, 0, 5]⟩), (EN.Certificate.SharedKeys.v15929, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 3 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-155755) 67108864, #[(⟨5, 1023, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 32767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03760, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v12271, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14419, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14419, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15699, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14481, ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v15738, ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v15738, ⟨#[3, 0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩), (EN.Certificate.SharedKeys.v15887, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14481, ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v15738, ⟨#[0, 3, 1, 4, 2, 5], #[0, 2, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v15738, ⟨#[3, 0, 1, 4, 2, 5], #[1, 2, 4, 0, 3, 5]⟩), (EN.Certificate.SharedKeys.v15887, ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v15794, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15911, ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v15911, ⟨#[4, 0, 1, 2, 3, 5], #[1, 2, 3, 4, 0, 5]⟩), (EN.Certificate.SharedKeys.v15929, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows01408
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01424

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-155755) 67108864, #[(⟨5, 1023, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 32767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03760, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v12271, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14419, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14419, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15699, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14481, ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v15738, ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v15738, ⟨#[3, 0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩), (EN.Certificate.SharedKeys.v15887, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14481, ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v15738, ⟨#[0, 3, 1, 4, 2, 5], #[0, 2, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v15738, ⟨#[3, 0, 1, 4, 2, 5], #[1, 2, 4, 0, 3, 5]⟩), (EN.Certificate.SharedKeys.v15887, ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v15794, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15911, ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v15911, ⟨#[4, 0, 1, 2, 3, 5], #[1, 2, 3, 4, 0, 5]⟩), (EN.Certificate.SharedKeys.v15929, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1391127) 67108864, #[(⟨5, 1023, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 16383, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03775, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v12240, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14403, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14403, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15704, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14425, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v15709, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v15709, ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v15891, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14425, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v15709, ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v15709, ⟨#[0, 3, 1, 4, 2, 5], #[0, 2, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v15891, ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v15744, ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v15896, ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v15896, ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v15932, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-208377) 33554432, #[(⟨5, 1023, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03771, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v12250, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14403, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14437, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15704, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14453, ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v15709, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v15755, ⟨#[3, 0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩), (EN.Certificate.SharedKeys.v15891, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14453, ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v15709, ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v15755, ⟨#[3, 0, 1, 4, 2, 5], #[1, 2, 4, 0, 3, 5]⟩), (EN.Certificate.SharedKeys.v15891, ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v15773, ⟨#[3, 0, 4, 1, 2, 5], #[1, 3, 4, 0, 2, 5]⟩), (EN.Certificate.SharedKeys.v15896, ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v15920, ⟨#[4, 0, 1, 2, 3, 5], #[1, 2, 3, 4, 0, 5]⟩), (EN.Certificate.SharedKeys.v15932, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowDirectOK pattern2 sizeOK2 1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-208377) 33554432, #[(⟨5, 1023, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-106515) 8388608, #[(⟨5, 1023, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03768, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v12276, ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v14425, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v14453, ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v15709, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v14453, ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v15709, ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v15755, ⟨#[3, 0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩), (EN.Certificate.SharedKeys.v15891, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14486, ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v15744, ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v15773, ⟨#[3, 0, 4, 1, 2, 5], #[1, 3, 4, 0, 2, 5]⟩), (EN.Certificate.SharedKeys.v15896, ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v15773, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15896, ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v15920, ⟨#[4, 0, 1, 2, 3, 5], #[1, 2, 3, 4, 0, 5]⟩), (EN.Certificate.SharedKeys.v15932, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowDirectOK pattern4 sizeOK4 3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-106515) 8388608, #[(⟨5, 1023, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-94761) 33554432, #[(⟨5, 1023, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 5887, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 16383, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 32767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03782, ⟨#[3, 2, 1, 0, 4], #[3, 2, 1, 0, 4]⟩), (EN.Certificate.SharedKeys.v12256, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14414, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14442, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15722, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14442, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v15722, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v15722, ⟨#[2, 3, 1, 0, 4, 5], #[3, 2, 0, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v15902, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14460, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v15733, ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v15761, ⟨#[0, 3, 1, 4, 2, 5], #[0, 2, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v15905, ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v15761, ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v15905, ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v15905, ⟨#[2, 4, 1, 0, 3, 5], #[3, 2, 0, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v15936, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowDirectOK pattern6 sizeOK6 0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-94761) 33554432, #[(⟨5, 1023, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 5887, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 16383, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 32767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-94761) 33554432, #[(⟨5, 1023, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 5887, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 32767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03782, ⟨#[3, 2, 1, 0, 4], #[3, 2, 1, 0, 4]⟩), (EN.Certificate.SharedKeys.v12256, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14414, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14442, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15722, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14442, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v15722, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v15722, ⟨#[2, 3, 1, 0, 4, 5], #[3, 2, 0, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v15902, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v14460, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v15733, ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v15761, ⟨#[0, 3, 1, 4, 2, 5], #[0, 2, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v15905, ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v15761, ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v15905, ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v15905, ⟨#[2, 4, 1, 0, 3, 5], #[3, 2, 0, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v15936, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowDirectOK pattern8 sizeOK8 0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-94761) 33554432, #[(⟨5, 1023, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 5887, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 32767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1493461) 67108864, #[(⟨5, 1023, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 32767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03780, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v12282, ⟨#[1, 2, 3, 4, 0, 5], #[4, 0, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14460, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14460, ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v15733, ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v14460, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15761, ⟨#[0, 3, 1, 4, 2, 5], #[0, 2, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v15761, ⟨#[3, 0, 1, 4, 2, 5], #[1, 2, 4, 0, 3, 5]⟩), (EN.Certificate.SharedKeys.v15905, ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v14460, ⟨#[3, 4, 2, 0, 1, 5], #[3, 4, 2, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15761, ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v15761, ⟨#[3, 0, 4, 1, 2, 5], #[1, 3, 4, 0, 2, 5]⟩), (EN.Certificate.SharedKeys.v15905, ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v15733, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v15905, ⟨#[2, 4, 1, 0, 3, 5], #[3, 2, 0, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v15905, ⟨#[4, 2, 1, 0, 3, 5], #[3, 2, 1, 4, 0, 5]⟩), (EN.Certificate.SharedKeys.v15936, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 0 ⟨1, (0, 1), (0, 1), #[0, 4]⟩
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1563745) 67108864, #[(⟨2, 1, 0, 0, #[0, 4]⟩, 1), (⟨2, 1, 0, 0, #[0, 5]⟩, -1), (⟨3, 3, 0, 0, #[4, 0, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 4, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00005, ⟨#[0, 1], #[0, 1]⟩), (EN.Certificate.SharedKeys.v00046, ⟨#[1, 0, 2], #[1, 0, 2]⟩), (EN.Certificate.SharedKeys.v00083, ⟨#[0, 1, 2], #[0, 1, 2]⟩)]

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
  replayPatternAt 0 ⟨1, (0, 1), (0, 1), #[0, 4]⟩
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-3678219) 67108864, #[(⟨2, 1, 0, 0, #[0, 4]⟩, 1), (⟨2, 1, 0, 0, #[1, 4]⟩, -1), (⟨3, 3, 0, 0, #[0, 4, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 4, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00009, ⟨#[0, 1], #[0, 1]⟩), (EN.Certificate.SharedKeys.v00026, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00083, ⟨#[0, 1, 2], #[0, 1, 2]⟩)]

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
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[3, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-813753) 16777216, #[(⟨3, 3, 0, 0, #[3, 0, 0]⟩, 1), (⟨3, 3, 0, 0, #[4, 0, 0]⟩, -1), (⟨4, 7, 0, 0, #[3, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[3, 0, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[3, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[3, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00046, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00136, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00303, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00421, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v00609, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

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
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[3, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (520649) 67108864, #[(⟨3, 3, 0, 0, #[3, 0, 0]⟩, 1), (⟨3, 3, 0, 0, #[3, 1, 0]⟩, -1), (⟨4, 13, 0, 0, #[0, 3, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[3, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 3, 0]⟩, -1), (⟨4, 31, 1, 1, #[3, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00045, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00176, ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩), (EN.Certificate.SharedKeys.v00303, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00479, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩), (EN.Certificate.SharedKeys.v00609, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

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
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[3, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1308921) 33554432, #[(⟨3, 3, 0, 0, #[3, 0, 0]⟩, 1), (⟨3, 3, 0, 0, #[3, 0, 1]⟩, -1), (⟨4, 13, 2, 2, #[3, 0, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[3, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 3, 0]⟩, -1), (⟨4, 31, 1, 1, #[3, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00044, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00249, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v00421, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v00479, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩), (EN.Certificate.SharedKeys.v00609, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows01424
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01440

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 1), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (438167) 33554432, #[(⟨4, 7, 0, 0, #[2, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[3, 0, 0, 0]⟩, -1), (⟨5, 15, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 2, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 63, 1, 1, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 63, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00136, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00736, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v00891, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v00956, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v01540, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00956, ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩), (EN.Certificate.SharedKeys.v01540, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v01635, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v01790, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨7, (0, 1), (0, 1), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-111399) 8388608, #[(⟨4, 7, 0, 0, #[2, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[2, 1, 0, 0]⟩, -1), (⟨5, 29, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 63, 1, 1, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 126, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00135, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00764, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v00891, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01292, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01540, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01292, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v01540, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v01709, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01790, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨7, (0, 1), (0, 1), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-218849) 8388608, #[(⟨4, 7, 0, 0, #[2, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[2, 0, 0, 1]⟩, -1), (⟨5, 29, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00134, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00822, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v00956, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v01292, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01540, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01387, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v01635, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v01709, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01790, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨7, (0, 1), (0, 1), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-218849) 8388608, #[(⟨4, 7, 0, 0, #[2, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[2, 0, 0, 1]⟩, -1), (⟨5, 29, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00134, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00822, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v00956, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v01292, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01540, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01387, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v01635, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v01709, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01790, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-544393) 16777216, #[(⟨5, 15, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 31, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 127, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 127, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 255, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 255, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00736, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03790, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v03838, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03858, ⟨#[0, 3, 1, 4, 5, 2], #[0, 2, 5, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v04155, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03858, ⟨#[0, 3, 4, 1, 5, 2], #[0, 3, 5, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v04155, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v04185, ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v04399, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03858, ⟨#[0, 3, 4, 5, 1, 2], #[0, 4, 5, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v04155, ⟨#[0, 2, 4, 5, 3, 1], #[0, 5, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v04185, ⟨#[0, 4, 2, 5, 3, 1], #[0, 5, 2, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v04399, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04185, ⟨#[0, 4, 5, 2, 3, 1], #[0, 5, 3, 4, 1, 2]⟩), (EN.Certificate.SharedKeys.v04399, ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v04429, ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩), (EN.Certificate.SharedKeys.v04478, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-85591) 4194304, #[(⟨5, 15, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 61, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 127, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 254, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 255, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 510, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00735, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03799, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03838, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04073, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04155, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04073, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v04155, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v04323, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04399, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04073, ⟨#[0, 2, 4, 5, 3, 1], #[0, 5, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v04155, ⟨#[0, 2, 4, 5, 3, 1], #[0, 5, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v04323, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04399, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04323, ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v04399, ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v04452, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04478, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (167763) 33554432, #[(⟨5, 15, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 61, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 255, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00734, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v03816, ⟨#[0, 3, 1, 4, 5, 2], #[0, 2, 5, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v03858, ⟨#[0, 3, 1, 4, 5, 2], #[0, 2, 5, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v04073, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04155, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04103, ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v04185, ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v04323, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04399, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04103, ⟨#[0, 4, 2, 5, 3, 1], #[0, 5, 2, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v04185, ⟨#[0, 4, 2, 5, 3, 1], #[0, 5, 2, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v04323, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04399, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04353, ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩), (EN.Certificate.SharedKeys.v04429, ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩), (EN.Certificate.SharedKeys.v04452, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04478, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (167763) 33554432, #[(⟨5, 15, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 61, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 255, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00734, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v03816, ⟨#[0, 3, 1, 4, 5, 2], #[0, 2, 5, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v03858, ⟨#[0, 3, 1, 4, 5, 2], #[0, 2, 5, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v04073, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04155, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04103, ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v04185, ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v04323, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04399, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04103, ⟨#[0, 4, 2, 5, 3, 1], #[0, 5, 2, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v04185, ⟨#[0, 4, 2, 5, 3, 1], #[0, 5, 2, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v04323, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04399, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04353, ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩), (EN.Certificate.SharedKeys.v04429, ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩), (EN.Certificate.SharedKeys.v04452, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04478, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (167763) 33554432, #[(⟨5, 15, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 61, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 255, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00734, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v03816, ⟨#[0, 3, 1, 4, 5, 2], #[0, 2, 5, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v03858, ⟨#[0, 3, 1, 4, 5, 2], #[0, 2, 5, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v04073, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04155, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04103, ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v04185, ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v04323, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04399, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04103, ⟨#[0, 4, 2, 5, 3, 1], #[0, 5, 2, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v04185, ⟨#[0, 4, 2, 5, 3, 1], #[0, 5, 2, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v04323, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04399, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04353, ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩), (EN.Certificate.SharedKeys.v04429, ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩), (EN.Certificate.SharedKeys.v04452, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04478, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 4 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-390072518140303128521893317543) 20282409603651670423947251286016, #[(⟨6, 31, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 31, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 63, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 255, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 255, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 511, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 511, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 1023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 1023, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03790, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15939, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v15948, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15952, ⟨#[0, 3, 1, 4, 5, 6, 2], #[0, 2, 6, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16005, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15952, ⟨#[0, 3, 4, 1, 5, 6, 2], #[0, 3, 6, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16005, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16010, ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16079, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15952, ⟨#[0, 3, 4, 5, 1, 6, 2], #[0, 4, 6, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16005, ⟨#[0, 2, 4, 5, 3, 6, 1], #[0, 6, 1, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16010, ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v16079, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16010, ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v16079, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v16084, ⟨#[0, 5, 2, 3, 4, 6, 1], #[0, 6, 2, 3, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v16121, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15952, ⟨#[0, 3, 4, 5, 6, 1, 2], #[0, 5, 6, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16005, ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16010, ⟨#[0, 4, 2, 5, 6, 3, 1], #[0, 6, 2, 5, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v16079, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16010, ⟨#[0, 4, 5, 2, 6, 3, 1], #[0, 6, 3, 5, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v16079, ⟨#[0, 2, 5, 3, 6, 4, 1], #[0, 6, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v16084, ⟨#[0, 5, 2, 3, 6, 4, 1], #[0, 6, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v16121, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16010, ⟨#[0, 4, 5, 6, 2, 3, 1], #[0, 6, 4, 5, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v16079, ⟨#[0, 2, 5, 6, 3, 4, 1], #[0, 6, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v16084, ⟨#[0, 5, 2, 6, 3, 4, 1], #[0, 6, 2, 4, 5, 1, 3]⟩), (EN.Certificate.SharedKeys.v16121, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v16084, ⟨#[0, 5, 6, 2, 3, 4, 1], #[0, 6, 3, 4, 5, 1, 2]⟩), (EN.Certificate.SharedKeys.v16121, ⟨#[0, 2, 6, 3, 4, 5, 1], #[0, 6, 1, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v16126, ⟨#[0, 6, 2, 3, 4, 5, 1], #[0, 6, 2, 3, 4, 5, 1]⟩), (EN.Certificate.SharedKeys.v16136, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-977522397979398640006241488997463055) 48576533260022579878717058408018608128, #[(⟨6, 31, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 31, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 255, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 510, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 511, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 1022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 1023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 2046, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03789, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15941, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15948, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15991, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16005, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15991, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16005, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16065, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16079, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15991, ⟨#[0, 2, 4, 5, 3, 6, 1], #[0, 6, 1, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16005, ⟨#[0, 2, 4, 5, 3, 6, 1], #[0, 6, 1, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16065, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16079, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16065, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v16079, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v16108, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16121, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15991, ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16005, ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16065, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16079, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16065, ⟨#[0, 2, 5, 3, 6, 4, 1], #[0, 6, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v16079, ⟨#[0, 2, 5, 3, 6, 4, 1], #[0, 6, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v16108, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16121, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16065, ⟨#[0, 2, 5, 6, 3, 4, 1], #[0, 6, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v16079, ⟨#[0, 2, 5, 6, 3, 4, 1], #[0, 6, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v16108, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v16121, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v16108, ⟨#[0, 2, 6, 3, 4, 5, 1], #[0, 6, 1, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v16121, ⟨#[0, 2, 6, 3, 4, 5, 1], #[0, 6, 1, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v16130, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16136, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-130548460412933742270078136371754289) 24288266630011289939358529204009304064, #[(⟨6, 31, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 31, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 255, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 510, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 511, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 510, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 511, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1022, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2046, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03788, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v15944, ⟨#[0, 3, 1, 4, 5, 6, 2], #[0, 2, 6, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15952, ⟨#[0, 3, 1, 4, 5, 6, 2], #[0, 2, 6, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15991, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16005, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15996, ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16010, ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16065, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16079, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15996, ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v16010, ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v16065, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16079, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16070, ⟨#[0, 5, 2, 3, 4, 6, 1], #[0, 6, 2, 3, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v16084, ⟨#[0, 5, 2, 3, 4, 6, 1], #[0, 6, 2, 3, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v16108, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16121, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15996, ⟨#[0, 4, 2, 5, 6, 3, 1], #[0, 6, 2, 5, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v16010, ⟨#[0, 4, 2, 5, 6, 3, 1], #[0, 6, 2, 5, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v16065, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16079, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16070, ⟨#[0, 5, 2, 3, 6, 4, 1], #[0, 6, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v16084, ⟨#[0, 5, 2, 3, 6, 4, 1], #[0, 6, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v16108, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16121, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16070, ⟨#[0, 5, 2, 6, 3, 4, 1], #[0, 6, 2, 4, 5, 1, 3]⟩), (EN.Certificate.SharedKeys.v16084, ⟨#[0, 5, 2, 6, 3, 4, 1], #[0, 6, 2, 4, 5, 1, 3]⟩), (EN.Certificate.SharedKeys.v16108, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v16121, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v16113, ⟨#[0, 6, 2, 3, 4, 5, 1], #[0, 6, 2, 3, 4, 5, 1]⟩), (EN.Certificate.SharedKeys.v16126, ⟨#[0, 6, 2, 3, 4, 5, 1], #[0, 6, 2, 3, 4, 5, 1]⟩), (EN.Certificate.SharedKeys.v16130, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16136, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-180353) 33554432, #[(⟨6, 31, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 31, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 255, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 510, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 511, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 510, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 511, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1022, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2046, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03788, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v15944, ⟨#[0, 3, 1, 4, 5, 6, 2], #[0, 2, 6, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15952, ⟨#[0, 3, 1, 4, 5, 6, 2], #[0, 2, 6, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15991, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16005, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15996, ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16010, ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16065, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16079, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15996, ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v16010, ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v16065, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16079, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16070, ⟨#[0, 5, 2, 3, 4, 6, 1], #[0, 6, 2, 3, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v16084, ⟨#[0, 5, 2, 3, 4, 6, 1], #[0, 6, 2, 3, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v16108, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16121, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15996, ⟨#[0, 4, 2, 5, 6, 3, 1], #[0, 6, 2, 5, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v16010, ⟨#[0, 4, 2, 5, 6, 3, 1], #[0, 6, 2, 5, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v16065, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16079, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16070, ⟨#[0, 5, 2, 3, 6, 4, 1], #[0, 6, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v16084, ⟨#[0, 5, 2, 3, 6, 4, 1], #[0, 6, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v16108, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16121, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16070, ⟨#[0, 5, 2, 6, 3, 4, 1], #[0, 6, 2, 4, 5, 1, 3]⟩), (EN.Certificate.SharedKeys.v16084, ⟨#[0, 5, 2, 6, 3, 4, 1], #[0, 6, 2, 4, 5, 1, 3]⟩), (EN.Certificate.SharedKeys.v16108, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v16121, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v16113, ⟨#[0, 6, 2, 3, 4, 5, 1], #[0, 6, 2, 3, 4, 5, 1]⟩), (EN.Certificate.SharedKeys.v16126, ⟨#[0, 6, 2, 3, 4, 5, 1], #[0, 6, 2, 3, 4, 5, 1]⟩), (EN.Certificate.SharedKeys.v16130, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16136, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-180353) 33554432, #[(⟨6, 31, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 31, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 255, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 510, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 511, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 510, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 511, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1022, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2046, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03788, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v15944, ⟨#[0, 3, 1, 4, 5, 6, 2], #[0, 2, 6, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15952, ⟨#[0, 3, 1, 4, 5, 6, 2], #[0, 2, 6, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15991, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16005, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15996, ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16010, ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16065, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16079, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15996, ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v16010, ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v16065, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16079, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16070, ⟨#[0, 5, 2, 3, 4, 6, 1], #[0, 6, 2, 3, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v16084, ⟨#[0, 5, 2, 3, 4, 6, 1], #[0, 6, 2, 3, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v16108, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16121, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15996, ⟨#[0, 4, 2, 5, 6, 3, 1], #[0, 6, 2, 5, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v16010, ⟨#[0, 4, 2, 5, 6, 3, 1], #[0, 6, 2, 5, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v16065, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16079, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16070, ⟨#[0, 5, 2, 3, 6, 4, 1], #[0, 6, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v16084, ⟨#[0, 5, 2, 3, 6, 4, 1], #[0, 6, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v16108, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16121, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16070, ⟨#[0, 5, 2, 6, 3, 4, 1], #[0, 6, 2, 4, 5, 1, 3]⟩), (EN.Certificate.SharedKeys.v16084, ⟨#[0, 5, 2, 6, 3, 4, 1], #[0, 6, 2, 4, 5, 1, 3]⟩), (EN.Certificate.SharedKeys.v16108, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v16121, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v16113, ⟨#[0, 6, 2, 3, 4, 5, 1], #[0, 6, 2, 3, 4, 5, 1]⟩), (EN.Certificate.SharedKeys.v16126, ⟨#[0, 6, 2, 3, 4, 5, 1], #[0, 6, 2, 3, 4, 5, 1]⟩), (EN.Certificate.SharedKeys.v16130, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16136, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-180353) 33554432, #[(⟨6, 31, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 31, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 255, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 510, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 511, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 510, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 511, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1022, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2046, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03788, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v15944, ⟨#[0, 3, 1, 4, 5, 6, 2], #[0, 2, 6, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15952, ⟨#[0, 3, 1, 4, 5, 6, 2], #[0, 2, 6, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15991, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16005, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15996, ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16010, ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16065, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16079, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15996, ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v16010, ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v16065, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16079, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16070, ⟨#[0, 5, 2, 3, 4, 6, 1], #[0, 6, 2, 3, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v16084, ⟨#[0, 5, 2, 3, 4, 6, 1], #[0, 6, 2, 3, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v16108, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16121, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15996, ⟨#[0, 4, 2, 5, 6, 3, 1], #[0, 6, 2, 5, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v16010, ⟨#[0, 4, 2, 5, 6, 3, 1], #[0, 6, 2, 5, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v16065, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16079, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16070, ⟨#[0, 5, 2, 3, 6, 4, 1], #[0, 6, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v16084, ⟨#[0, 5, 2, 3, 6, 4, 1], #[0, 6, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v16108, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16121, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16070, ⟨#[0, 5, 2, 6, 3, 4, 1], #[0, 6, 2, 4, 5, 1, 3]⟩), (EN.Certificate.SharedKeys.v16084, ⟨#[0, 5, 2, 6, 3, 4, 1], #[0, 6, 2, 4, 5, 1, 3]⟩), (EN.Certificate.SharedKeys.v16108, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v16121, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v16113, ⟨#[0, 6, 2, 3, 4, 5, 1], #[0, 6, 2, 3, 4, 5, 1]⟩), (EN.Certificate.SharedKeys.v16126, ⟨#[0, 6, 2, 3, 4, 5, 1], #[0, 6, 2, 3, 4, 5, 1]⟩), (EN.Certificate.SharedKeys.v16130, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16136, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[3, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-45981) 33554432, #[(⟨3, 3, 0, 1, #[3, 0, 0]⟩, 1), (⟨3, 3, 0, 1, #[4, 0, 0]⟩, -1), (⟨4, 7, 0, 1, #[3, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[3, 0, 0, 0]⟩, -2), (⟨4, 31, 1, 2, #[3, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00068, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00160, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00362, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00362, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v00633, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows01440
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01456

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[3, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1397) 16777216, #[(⟨3, 3, 0, 1, #[3, 0, 0]⟩, 1), (⟨3, 3, 0, 1, #[3, 0, 1]⟩, -1), (⟨4, 13, 0, 2, #[3, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[3, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[3, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 2, #[3, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00067, ⟨#[0, 2, 1], #[0, 2, 1]⟩), (EN.Certificate.SharedKeys.v00214, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00362, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00512, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (EN.Certificate.SharedKeys.v00633, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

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
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[3, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1397) 16777216, #[(⟨3, 3, 0, 1, #[3, 0, 0]⟩, 1), (⟨3, 3, 0, 1, #[3, 0, 1]⟩, -1), (⟨4, 13, 0, 2, #[3, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[3, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[3, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 2, #[3, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00067, ⟨#[0, 2, 1], #[0, 2, 1]⟩), (EN.Certificate.SharedKeys.v00214, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00362, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00512, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (EN.Certificate.SharedKeys.v00633, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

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
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-89691) 2097152, #[(⟨4, 7, 0, 1, #[2, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 1, #[3, 0, 0, 0]⟩, -1), (⟨5, 15, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 63, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 127, 1, 2, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00160, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00748, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v00924, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v00924, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v01556, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00968, ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩), (EN.Certificate.SharedKeys.v01577, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v01577, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v01806, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-322955) 16777216, #[(⟨4, 7, 0, 1, #[2, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 1, #[2, 0, 1, 0]⟩, -1), (⟨5, 29, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00159, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v00785, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v00924, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01308, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01556, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01329, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v01577, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v01725, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01806, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-322955) 16777216, #[(⟨4, 7, 0, 1, #[2, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 1, #[2, 0, 1, 0]⟩, -1), (⟨5, 29, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00159, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v00785, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v00924, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01308, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01556, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01329, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v01577, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v01725, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01806, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-2803951) 33554432, #[(⟨4, 7, 0, 1, #[2, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 1, #[2, 0, 0, 1]⟩, -1), (⟨5, 29, 2, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 63, 1, 3, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 126, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00158, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00838, ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩), (EN.Certificate.SharedKeys.v00968, ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩), (EN.Certificate.SharedKeys.v01329, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v01577, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v01329, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v01577, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v01725, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01806, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (90645) 4194304, #[(⟨5, 15, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 31, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 255, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 511, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00748, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03794, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v03848, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03848, ⟨#[0, 3, 1, 4, 5, 2], #[0, 2, 5, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v04160, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03863, ⟨#[0, 3, 4, 1, 5, 2], #[0, 3, 5, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v04167, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v04167, ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v04405, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03863, ⟨#[0, 3, 4, 5, 1, 2], #[0, 4, 5, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v04167, ⟨#[0, 2, 4, 5, 3, 1], #[0, 5, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v04167, ⟨#[0, 4, 2, 5, 3, 1], #[0, 5, 2, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v04405, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04190, ⟨#[0, 4, 5, 2, 3, 1], #[0, 5, 3, 4, 1, 2]⟩), (EN.Certificate.SharedKeys.v04411, ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v04411, ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩), (EN.Certificate.SharedKeys.v04483, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-149583) 33554432, #[(⟨5, 15, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 61, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 255, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00747, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v03805, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03848, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04078, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04160, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04085, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v04167, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v04329, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04405, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04085, ⟨#[0, 2, 4, 5, 3, 1], #[0, 5, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v04167, ⟨#[0, 2, 4, 5, 3, 1], #[0, 5, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v04329, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04405, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04335, ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v04411, ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v04457, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04483, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-149583) 33554432, #[(⟨5, 15, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 61, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 255, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00747, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v03805, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03848, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04078, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04160, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04085, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v04167, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v04329, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04405, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04085, ⟨#[0, 2, 4, 5, 3, 1], #[0, 5, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v04167, ⟨#[0, 2, 4, 5, 3, 1], #[0, 5, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v04329, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04405, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04335, ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v04411, ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v04457, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04483, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-930795) 33554432, #[(⟨5, 15, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 61, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 255, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 510, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00746, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v03822, ⟨#[0, 3, 4, 1, 5, 2], #[0, 3, 5, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v03863, ⟨#[0, 3, 4, 1, 5, 2], #[0, 3, 5, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v04085, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v04167, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v04085, ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v04167, ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v04329, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04405, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04108, ⟨#[0, 4, 5, 2, 3, 1], #[0, 5, 3, 4, 1, 2]⟩), (EN.Certificate.SharedKeys.v04190, ⟨#[0, 4, 5, 2, 3, 1], #[0, 5, 3, 4, 1, 2]⟩), (EN.Certificate.SharedKeys.v04335, ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v04411, ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v04335, ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩), (EN.Certificate.SharedKeys.v04411, ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩), (EN.Certificate.SharedKeys.v04457, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04483, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-930795) 33554432, #[(⟨5, 15, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 61, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 255, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 510, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00746, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v03822, ⟨#[0, 3, 4, 1, 5, 2], #[0, 3, 5, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v03863, ⟨#[0, 3, 4, 1, 5, 2], #[0, 3, 5, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v04085, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v04167, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v04085, ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v04167, ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v04329, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04405, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04108, ⟨#[0, 4, 5, 2, 3, 1], #[0, 5, 3, 4, 1, 2]⟩), (EN.Certificate.SharedKeys.v04190, ⟨#[0, 4, 5, 2, 3, 1], #[0, 5, 3, 4, 1, 2]⟩), (EN.Certificate.SharedKeys.v04335, ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v04411, ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v04335, ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩), (EN.Certificate.SharedKeys.v04411, ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩), (EN.Certificate.SharedKeys.v04457, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04483, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 4 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-39833289520992077055415130115) 20282409603651670423947251286016, #[(⟨6, 31, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 31, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 63, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 255, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 255, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 511, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 255, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 511, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 1023, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 511, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2047, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03794, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15940, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v15950, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15950, ⟨#[0, 3, 1, 4, 5, 6, 2], #[0, 2, 6, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16006, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15953, ⟨#[0, 3, 4, 1, 5, 6, 2], #[0, 3, 6, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16007, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16007, ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16080, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15953, ⟨#[0, 3, 4, 5, 1, 6, 2], #[0, 4, 6, 1, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16007, ⟨#[0, 2, 4, 5, 3, 6, 1], #[0, 6, 1, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16007, ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩), (EN.Certificate.SharedKeys.v16080, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16011, ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v16081, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v16081, ⟨#[0, 5, 2, 3, 4, 6, 1], #[0, 6, 2, 3, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v16122, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15953, ⟨#[0, 3, 4, 5, 6, 1, 2], #[0, 5, 6, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16007, ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16007, ⟨#[0, 4, 2, 5, 6, 3, 1], #[0, 6, 2, 5, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v16080, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16011, ⟨#[0, 4, 5, 2, 6, 3, 1], #[0, 6, 3, 5, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v16081, ⟨#[0, 2, 5, 3, 6, 4, 1], #[0, 6, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v16081, ⟨#[0, 5, 2, 3, 6, 4, 1], #[0, 6, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v16122, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16011, ⟨#[0, 4, 5, 6, 2, 3, 1], #[0, 6, 4, 5, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v16081, ⟨#[0, 2, 5, 6, 3, 4, 1], #[0, 6, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v16081, ⟨#[0, 5, 2, 6, 3, 4, 1], #[0, 6, 2, 4, 5, 1, 3]⟩), (EN.Certificate.SharedKeys.v16122, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v16085, ⟨#[0, 5, 6, 2, 3, 4, 1], #[0, 6, 3, 4, 5, 1, 2]⟩), (EN.Certificate.SharedKeys.v16123, ⟨#[0, 2, 6, 3, 4, 5, 1], #[0, 6, 1, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v16123, ⟨#[0, 6, 2, 3, 4, 5, 1], #[0, 6, 2, 3, 4, 5, 1]⟩), (EN.Certificate.SharedKeys.v16137, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (212372065365956861511991140857886599) 13856374333745918986868891555570122752, #[(⟨6, 31, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 31, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 255, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 510, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 511, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 510, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 511, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1022, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1023, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1022, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2046, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03793, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15942, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15950, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15992, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16006, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15993, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16007, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16066, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16080, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15993, ⟨#[0, 2, 4, 5, 3, 6, 1], #[0, 6, 1, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16007, ⟨#[0, 2, 4, 5, 3, 6, 1], #[0, 6, 1, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16066, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16080, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16067, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v16081, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v16109, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16122, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15993, ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16007, ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16066, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16080, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16067, ⟨#[0, 2, 5, 3, 6, 4, 1], #[0, 6, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v16081, ⟨#[0, 2, 5, 3, 6, 4, 1], #[0, 6, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v16109, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16122, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16067, ⟨#[0, 2, 5, 6, 3, 4, 1], #[0, 6, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v16081, ⟨#[0, 2, 5, 6, 3, 4, 1], #[0, 6, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v16109, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v16122, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v16110, ⟨#[0, 2, 6, 3, 4, 5, 1], #[0, 6, 1, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v16123, ⟨#[0, 2, 6, 3, 4, 5, 1], #[0, 6, 1, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v16131, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16137, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (257139) 16777216, #[(⟨6, 31, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 31, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 255, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 510, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 511, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 510, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 511, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1022, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1023, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 1022, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1023, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2046, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03793, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15942, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15950, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15992, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16006, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15993, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16007, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16066, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16080, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15993, ⟨#[0, 2, 4, 5, 3, 6, 1], #[0, 6, 1, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16007, ⟨#[0, 2, 4, 5, 3, 6, 1], #[0, 6, 1, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16066, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16080, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v16067, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v16081, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v16109, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16122, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15993, ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16007, ⟨#[0, 2, 4, 5, 6, 3, 1], #[0, 6, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16066, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16080, ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v16067, ⟨#[0, 2, 5, 3, 6, 4, 1], #[0, 6, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v16081, ⟨#[0, 2, 5, 3, 6, 4, 1], #[0, 6, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v16109, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16122, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16067, ⟨#[0, 2, 5, 6, 3, 4, 1], #[0, 6, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v16081, ⟨#[0, 2, 5, 6, 3, 4, 1], #[0, 6, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v16109, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v16122, ⟨#[0, 2, 3, 6, 4, 5, 1], #[0, 6, 1, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v16110, ⟨#[0, 2, 6, 3, 4, 5, 1], #[0, 6, 1, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v16123, ⟨#[0, 2, 6, 3, 4, 5, 1], #[0, 6, 1, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v16131, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16137, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-32002967400643543121779463321623049) 6928187166872959493434445777785061376, #[(⟨6, 31, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 31, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 125, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 255, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 510, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 255, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 510, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 511, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 1022, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1023, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 510, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1023, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2046, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03792, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v15945, ⟨#[0, 3, 4, 1, 5, 6, 2], #[0, 3, 6, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v15953, ⟨#[0, 3, 4, 1, 5, 6, 2], #[0, 3, 6, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v15993, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16007, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v15993, ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16007, ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16066, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16080, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15997, ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v16011, ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v16067, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v16081, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v16067, ⟨#[0, 5, 2, 3, 4, 6, 1], #[0, 6, 2, 3, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v16081, ⟨#[0, 5, 2, 3, 4, 6, 1], #[0, 6, 2, 3, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v16109, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16122, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15997, ⟨#[0, 4, 5, 2, 6, 3, 1], #[0, 6, 3, 5, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v16011, ⟨#[0, 4, 5, 2, 6, 3, 1], #[0, 6, 3, 5, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v16067, ⟨#[0, 2, 5, 3, 6, 4, 1], #[0, 6, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v16081, ⟨#[0, 2, 5, 3, 6, 4, 1], #[0, 6, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v16067, ⟨#[0, 5, 2, 3, 6, 4, 1], #[0, 6, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v16081, ⟨#[0, 5, 2, 3, 6, 4, 1], #[0, 6, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v16109, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16122, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16071, ⟨#[0, 5, 6, 2, 3, 4, 1], #[0, 6, 3, 4, 5, 1, 2]⟩), (EN.Certificate.SharedKeys.v16085, ⟨#[0, 5, 6, 2, 3, 4, 1], #[0, 6, 3, 4, 5, 1, 2]⟩), (EN.Certificate.SharedKeys.v16110, ⟨#[0, 2, 6, 3, 4, 5, 1], #[0, 6, 1, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v16123, ⟨#[0, 2, 6, 3, 4, 5, 1], #[0, 6, 1, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v16110, ⟨#[0, 6, 2, 3, 4, 5, 1], #[0, 6, 2, 3, 4, 5, 1]⟩), (EN.Certificate.SharedKeys.v16123, ⟨#[0, 6, 2, 3, 4, 5, 1], #[0, 6, 2, 3, 4, 5, 1]⟩), (EN.Certificate.SharedKeys.v16131, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16137, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-309991) 67108864, #[(⟨6, 31, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 31, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 125, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 255, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 510, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 255, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 510, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 511, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 1022, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1023, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 510, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1023, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2046, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2047, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03792, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v15945, ⟨#[0, 3, 4, 1, 5, 6, 2], #[0, 3, 6, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v15953, ⟨#[0, 3, 4, 1, 5, 6, 2], #[0, 3, 6, 1, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v15993, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16007, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v15993, ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16007, ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v16066, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16080, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15997, ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v16011, ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩), (EN.Certificate.SharedKeys.v16067, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v16081, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v16067, ⟨#[0, 5, 2, 3, 4, 6, 1], #[0, 6, 2, 3, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v16081, ⟨#[0, 5, 2, 3, 4, 6, 1], #[0, 6, 2, 3, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v16109, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16122, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15997, ⟨#[0, 4, 5, 2, 6, 3, 1], #[0, 6, 3, 5, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v16011, ⟨#[0, 4, 5, 2, 6, 3, 1], #[0, 6, 3, 5, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v16067, ⟨#[0, 2, 5, 3, 6, 4, 1], #[0, 6, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v16081, ⟨#[0, 2, 5, 3, 6, 4, 1], #[0, 6, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v16067, ⟨#[0, 5, 2, 3, 6, 4, 1], #[0, 6, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v16081, ⟨#[0, 5, 2, 3, 6, 4, 1], #[0, 6, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v16109, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16122, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16071, ⟨#[0, 5, 6, 2, 3, 4, 1], #[0, 6, 3, 4, 5, 1, 2]⟩), (EN.Certificate.SharedKeys.v16085, ⟨#[0, 5, 6, 2, 3, 4, 1], #[0, 6, 3, 4, 5, 1, 2]⟩), (EN.Certificate.SharedKeys.v16110, ⟨#[0, 2, 6, 3, 4, 5, 1], #[0, 6, 1, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v16123, ⟨#[0, 2, 6, 3, 4, 5, 1], #[0, 6, 1, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v16110, ⟨#[0, 6, 2, 3, 4, 5, 1], #[0, 6, 2, 3, 4, 5, 1]⟩), (EN.Certificate.SharedKeys.v16123, ⟨#[0, 6, 2, 3, 4, 5, 1], #[0, 6, 2, 3, 4, 5, 1]⟩), (EN.Certificate.SharedKeys.v16131, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16137, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows01456
end
