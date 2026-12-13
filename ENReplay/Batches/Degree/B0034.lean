module
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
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
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import EN.Certificate.ReplayMin.Minimum7
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows02176

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[2, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-441627) 33554432, #[(⟨3, 7, 0, 1, #[2, 0, 1]⟩, 1), (⟨3, 7, 0, 1, #[2, 0, 2]⟩, -1), (⟨4, 15, 0, 3, #[1, 2, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[2, 1, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 1, 2, 0]⟩, -1), (⟨4, 63, 0, 1, #[2, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00108, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00392, ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩), (EN.Certificate.SharedKeys.v00573, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v00649, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩), (EN.Certificate.SharedKeys.v00715, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]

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
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[2, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (72875) 67108864, #[(⟨3, 7, 0, 1, #[2, 0, 1]⟩, 1), (⟨3, 7, 0, 1, #[2, 1, 1]⟩, -1), (⟨4, 15, 0, 3, #[0, 2, 1, 0]⟩, -1), (⟨4, 31, 0, 1, #[2, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 1, 2, 0]⟩, -1), (⟨4, 63, 0, 1, #[2, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00109, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00381, ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩), (EN.Certificate.SharedKeys.v00572, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00649, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩), (EN.Certificate.SharedKeys.v00715, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 2, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-195) 2097152, #[(⟨4, 15, 0, 3, #[0, 2, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 3, 0, 0]⟩, -1), (⟨5, 59, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00382, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01140, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01513, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02100, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02338, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02606, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02896, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v03206, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03452, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 2, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (157147) 67108864, #[(⟨4, 15, 0, 3, #[0, 2, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[1, 2, 0, 0]⟩, -1), (⟨5, 31, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00392, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00935, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01513, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v01587, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02338, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02471, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02896, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v03005, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v03452, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 2, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-110803) 67108864, #[(⟨4, 15, 0, 3, #[0, 2, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 2, 1, 0]⟩, -1), (⟨5, 59, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00381, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01210, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v01587, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02100, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02338, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02740, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v03005, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v03206, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03452, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 2, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-559561) 33554432, #[(⟨4, 15, 0, 3, #[0, 2, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 2, 0, 1]⟩, -1), (⟨5, 185, 4, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00380, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v02000, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02471, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02606, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02896, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02740, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v03005, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v03206, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03452, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (70467) 4194304, #[(⟨4, 15, 0, 1, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 1, #[2, 0, 1, 0]⟩, -1), (⟨5, 31, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 207, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 2, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00326, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00902, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01480, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v01481, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02306, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02458, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02856, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02859, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v03369, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (856399) 67108864, #[(⟨4, 15, 0, 1, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 1, #[1, 0, 2, 0]⟩, -1), (⟨5, 59, 0, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 2, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00322, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01139, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v01481, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02063, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02306, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02605, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v02859, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v03123, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03369, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-7953257) 67108864, #[(⟨4, 15, 0, 1, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 1, #[1, 1, 1, 0]⟩, -1), (⟨5, 59, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 2, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00323, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01138, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v01480, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02063, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02306, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02602, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02856, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v03123, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03369, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (1025839) 67108864, #[(⟨4, 15, 0, 1, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 1, #[1, 0, 1, 1]⟩, -1), (⟨5, 185, 4, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 2, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00321, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01984, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02458, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02602, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02856, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02605, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v02859, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v03123, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03369, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨59, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-157493) 67108864, #[(⟨5, 59, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01140, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03978, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04265, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05226, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05894, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05510, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06423, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08356, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08927, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06098, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06450, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v08689, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08947, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09637, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10239, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10633, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10882, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨59, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-232573) 33554432, #[(⟨5, 59, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01139, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03990, ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v04265, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05246, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v05894, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06080, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06423, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08669, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08927, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05530, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06450, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v08369, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08947, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09650, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v10239, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10646, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10882, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨59, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-915065) 16777216, #[(⟨5, 59, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 691, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01138, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04913, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05226, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05246, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v05894, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08238, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08356, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08669, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08927, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08251, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08689, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08369, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08947, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10364, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10633, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10646, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10882, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨59, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-397065) 33554432, #[(⟨5, 59, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01137, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05079, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05510, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06080, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06423, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08238, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08356, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08669, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08927, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09526, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v09637, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v09650, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v10239, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10364, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10633, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10646, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10882, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨59, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-6569) 4194304, #[(⟨5, 59, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 694, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01136, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05105, ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v06098, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05530, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06450, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v08251, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08689, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08369, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08947, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09526, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v09637, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v09650, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v10239, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10364, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10633, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10646, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10882, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-825745) 67108864, #[(⟨5, 31, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 63, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 703, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 767, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 927, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00902, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03841, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04135, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04136, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04650, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04865, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05707, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05710, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v06865, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04865, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05707, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05710, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v06865, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07333, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07919, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07920, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08165, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows02176
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02192

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-2262031) 67108864, #[(⟨5, 31, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 123, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 767, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 958, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00898, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03977, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04136, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04569, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04650, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05509, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05710, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v06665, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06865, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05509, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v05710, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v06665, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06865, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07720, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07920, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08075, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08165, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-11117) 524288, #[(⟨5, 31, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 123, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 703, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 766, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 767, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 958, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00899, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03976, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04135, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04569, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04650, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05506, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05707, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v06665, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06865, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05506, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05707, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v06665, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06865, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07719, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07919, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08075, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08165, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-617895) 33554432, #[(⟨5, 31, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 663, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00897, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04792, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v04865, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05506, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05707, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05509, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05710, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v06665, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06865, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07223, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07333, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07719, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07919, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07720, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07920, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08075, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08165, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowDirectOK pattern2 sizeOK2 3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-617895) 33554432, #[(⟨5, 31, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 663, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨123, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-866973) 67108864, #[(⟨6, 123, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7153, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03978, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15976, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16047, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16305, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16486, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16349, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16581, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17700, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17825, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16746, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16972, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18157, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18559, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18255, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18681, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19154, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19672, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16746, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16972, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18157, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18559, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18255, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18681, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19154, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19672, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19409, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19472, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20073, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20392, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20175, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20442, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20535, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20641, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨123, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-126729) 67108864, #[(⟨6, 123, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03977, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16023, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16047, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16438, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16486, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16528, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16581, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17787, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17825, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16914, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16972, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18468, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18559, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18635, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18681, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19606, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19672, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16914, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16972, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18468, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18559, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18635, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18681, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19606, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19672, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18991, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19472, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20363, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20392, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20415, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20442, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20583, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20641, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨123, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-71453) 16777216, #[(⟨6, 123, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2419, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7862, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03976, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16231, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16305, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16438, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16486, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17680, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17700, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17787, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17825, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18084, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18157, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18468, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18559, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19099, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19154, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19606, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19672, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18084, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18157, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18468, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18559, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19099, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19154, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19606, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19672, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20034, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20073, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20363, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20392, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20487, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20535, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20583, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20641, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨123, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (278823) 16777216, #[(⟨6, 123, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2422, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7866, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03975, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16283, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16349, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16528, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16581, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17680, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17700, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17787, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17825, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18218, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18255, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18635, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18681, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19099, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19154, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19606, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19672, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18218, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18255, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18635, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18681, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19099, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19154, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19606, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19672, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20136, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20175, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20415, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20442, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20487, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20535, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20583, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20641, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨123, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (859599) 33554432, #[(⟨6, 123, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03974, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16696, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16746, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16914, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16972, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18084, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18157, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18468, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18559, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18218, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18255, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18635, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18681, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19099, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19154, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19606, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19672, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18942, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19409, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v18991, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19472, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20034, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20073, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20363, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20392, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20136, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20175, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20415, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20442, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20487, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20535, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20583, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20641, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowDirectOK pattern8 sizeOK8 4 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (859599) 33554432, #[(⟨6, 123, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (48473) 67108864, #[(⟨4, 15, 0, 2, #[1, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[2, 1, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 3, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00361, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00923, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01497, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v01575, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02322, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02447, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02838, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02955, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v03390, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1124779) 33554432, #[(⟨4, 15, 0, 2, #[1, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[1, 2, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00357, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01160, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v01497, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02084, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02322, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02584, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02838, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v03144, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03390, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-655967) 16777216, #[(⟨4, 15, 0, 2, #[1, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[1, 1, 1, 0]⟩, -1), (⟨5, 59, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00356, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01201, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v01575, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02084, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02322, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02657, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v02955, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v03144, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03390, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-202753) 33554432, #[(⟨4, 15, 0, 2, #[1, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[1, 1, 0, 1]⟩, -1), (⟨5, 185, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 207, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00355, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01877, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02447, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02584, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02838, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02657, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v02955, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v03144, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03390, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨59, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-252579) 33554432, #[(⟨5, 59, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01161, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03985, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04271, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05240, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05900, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05517, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06430, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08363, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08934, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06092, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06443, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v08696, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08954, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09630, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10232, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10640, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10889, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨59, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (744065) 67108864, #[(⟨5, 59, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01160, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03996, ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v04271, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05253, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v05900, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06086, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06430, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08676, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08934, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05523, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06443, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v08376, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08954, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09643, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v10232, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10653, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10889, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows02192
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02208

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-668709) 33554432, #[(⟨5, 59, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 691, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01159, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04920, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05240, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05253, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v05900, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08245, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08363, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08676, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08934, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08258, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08696, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08376, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08954, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10371, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10640, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10653, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10889, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨59, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (848527) 67108864, #[(⟨5, 59, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01158, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05086, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05517, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06086, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06430, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08245, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08363, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08676, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08934, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09519, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v09630, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v09643, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v10232, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10371, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10640, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10653, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10889, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨59, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (992045) 33554432, #[(⟨5, 59, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 694, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01157, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05091, ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v06092, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05523, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06443, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v08258, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08696, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08376, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08954, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09519, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v09630, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v09643, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v10232, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10371, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10640, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10653, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10889, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-689879) 33554432, #[(⟨5, 31, 0, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00923, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03847, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04142, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04165, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04656, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04861, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05703, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05749, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v06872, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04872, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05717, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05755, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06879, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07340, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07927, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07958, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08172, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-789065) 67108864, #[(⟨5, 31, 0, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00918, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03984, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04142, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04576, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04656, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05502, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05703, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v06672, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06872, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05516, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05717, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v06679, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06879, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07727, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07927, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08082, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08172, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (234777) 67108864, #[(⟨5, 31, 0, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 123, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00917, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04008, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04165, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04576, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04656, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05548, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05749, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v06672, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06872, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05590, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v05755, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06679, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06879, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07758, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07958, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08082, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08172, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-952031) 33554432, #[(⟨5, 31, 0, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 663, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00916, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04761, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v04861, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05502, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05703, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05548, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05749, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v06672, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06872, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07230, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07340, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07727, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07927, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07758, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07958, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08082, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08172, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-719251) 67108864, #[(⟨5, 31, 0, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00915, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04799, ⟨#[0, 2, 3, 5, 1, 4], #[0, 4, 1, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v04872, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05516, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05717, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05590, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v05755, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06679, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06879, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07230, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07340, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07727, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07927, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07758, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07958, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08082, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08172, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 4 ⟨123, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-377965) 67108864, #[(⟨6, 123, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03985, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15977, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16048, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16307, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16487, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16350, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16582, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17701, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17826, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16745, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16971, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18158, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18560, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18254, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18680, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19155, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19673, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16747, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16973, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18159, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18561, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18256, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18682, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19156, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19674, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19408, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19471, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20074, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20393, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20176, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20443, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20536, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20642, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨123, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (105) 4096, #[(⟨6, 123, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03984, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16024, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16048, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16439, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16487, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16529, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16582, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17788, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17826, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16913, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16971, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18469, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18560, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18634, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18680, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19607, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19673, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16915, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16973, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18470, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18561, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18636, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18682, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19608, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19674, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18990, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19471, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20364, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20393, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20416, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20443, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20584, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20642, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨123, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-425581) 67108864, #[(⟨6, 123, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2419, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03983, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16232, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16307, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16439, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16487, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17681, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17701, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17788, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17826, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18085, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18158, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18469, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18560, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19100, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19155, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19607, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19673, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18086, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18159, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18470, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18561, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19101, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19156, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19608, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19674, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20035, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20074, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20364, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20393, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20488, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20536, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20584, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20642, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨123, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1413965) 67108864, #[(⟨6, 123, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2422, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03982, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16284, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16350, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16529, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16582, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17681, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17701, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17788, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17826, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18217, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18254, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18634, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18680, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19100, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19155, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19607, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19673, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18219, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18256, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18636, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18682, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19101, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19156, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19608, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19674, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20137, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20176, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20416, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20443, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20488, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20536, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20584, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20642, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨123, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (94269) 16777216, #[(⟨6, 123, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2859, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03981, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16695, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16745, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16913, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16971, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18085, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18158, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18469, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18560, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18217, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18254, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18634, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18680, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19100, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19155, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19607, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19673, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18941, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19408, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v18990, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19471, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20035, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20074, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20364, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20393, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20137, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20176, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20416, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20443, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20488, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20536, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20584, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20642, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨123, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-76451) 33554432, #[(⟨6, 123, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03980, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16697, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16747, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16915, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16973, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18086, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18159, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18470, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18561, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18219, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18256, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18636, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18682, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19101, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19156, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19608, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19674, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18941, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19408, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v18990, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19471, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20035, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20074, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20364, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20393, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20137, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20176, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20416, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20443, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20488, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20536, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20584, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20642, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[1, 0, 2]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-2832905) 67108864, #[(⟨3, 7, 0, 1, #[1, 0, 2]⟩, 1), (⟨3, 7, 0, 1, #[1, 0, 3]⟩, -1), (⟨4, 15, 0, 3, #[2, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[1, 2, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 2, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[1, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00103, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00396, ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩), (EN.Certificate.SharedKeys.v00569, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v00652, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩), (EN.Certificate.SharedKeys.v00711, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]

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
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[1, 0, 2]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (588743) 67108864, #[(⟨3, 7, 0, 1, #[1, 0, 2]⟩, 1), (⟨3, 7, 0, 1, #[2, 0, 2]⟩, -1), (⟨4, 15, 0, 1, #[1, 0, 2, 0]⟩, -1), (⟨4, 31, 0, 1, #[1, 2, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[1, 0, 2, 0]⟩, -1), (⟨4, 63, 0, 1, #[1, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00108, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00322, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00565, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00569, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v00711, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows02208
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02224

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[1, 0, 2]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-394831) 67108864, #[(⟨3, 7, 0, 1, #[1, 0, 2]⟩, 1), (⟨3, 7, 0, 1, #[1, 1, 2]⟩, -1), (⟨4, 15, 0, 3, #[0, 1, 2, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 2, 1, 0]⟩, -1), (⟨4, 31, 0, 1, #[1, 0, 2, 0]⟩, -1), (⟨4, 63, 0, 1, #[1, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00105, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00378, ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩), (EN.Certificate.SharedKeys.v00565, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00652, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩), (EN.Certificate.SharedKeys.v00711, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (83445) 33554432, #[(⟨4, 15, 0, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 0, 1, #[0, 0, 3, 0]⟩, -1), (⟨5, 59, 0, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00313, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01134, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v01476, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02058, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02301, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02600, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v02854, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v03115, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03361, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (17367) 33554432, #[(⟨4, 15, 0, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 0, 1, #[1, 0, 2, 0]⟩, -1), (⟨5, 31, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 207, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00322, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00898, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01471, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v01476, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02301, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02451, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02842, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02854, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v03361, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (9017) 67108864, #[(⟨4, 15, 0, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 0, 1, #[0, 1, 2, 0]⟩, -1), (⟨5, 59, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00316, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01129, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v01471, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02058, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02301, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02588, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02842, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v03115, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03361, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (573029) 67108864, #[(⟨4, 15, 0, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 0, 1, #[0, 0, 2, 1]⟩, -1), (⟨5, 185, 4, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00312, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01980, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02451, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02588, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02842, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02600, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v02854, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v03115, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03361, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-141199) 33554432, #[(⟨4, 15, 0, 3, #[1, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[2, 1, 0, 0]⟩, -1), (⟨5, 31, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00396, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00939, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01518, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v01596, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02343, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02475, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02901, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v03017, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v03461, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1221091) 67108864, #[(⟨4, 15, 0, 3, #[1, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[1, 2, 0, 0]⟩, -1), (⟨5, 59, 0, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00392, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01139, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01518, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02105, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02343, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02605, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02901, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v03215, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03461, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-643145) 67108864, #[(⟨4, 15, 0, 3, #[1, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[1, 1, 1, 0]⟩, -1), (⟨5, 59, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00391, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01214, ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v01596, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02105, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02343, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02746, ⟨#[1, 4, 0, 2, 3], #[2, 0, 3, 4, 1]⟩), (EN.Certificate.SharedKeys.v03017, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v03215, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03461, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-305925) 8388608, #[(⟨4, 15, 0, 3, #[1, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[1, 1, 0, 1]⟩, -1), (⟨5, 185, 4, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00390, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v02004, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02475, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02605, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02901, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02746, ⟨#[1, 4, 0, 2, 3], #[2, 0, 3, 4, 1]⟩), (EN.Certificate.SharedKeys.v03017, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v03215, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03461, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨59, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (14019) 33554432, #[(⟨5, 59, 0, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01134, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03991, ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v04264, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05247, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v05893, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06079, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06422, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08668, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08926, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05531, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06451, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v08370, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08948, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09651, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v10238, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10647, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10881, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨59, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (225887) 33554432, #[(⟨5, 59, 0, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01139, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03977, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04264, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05225, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05893, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05509, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06422, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08355, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08926, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06099, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06451, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v08690, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08948, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09636, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10238, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10632, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10881, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨59, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1372773) 67108864, #[(⟨5, 59, 0, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 691, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01133, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04912, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05225, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05247, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v05893, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08237, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v08355, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08668, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08926, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08252, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08690, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08370, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08948, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10363, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10632, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10647, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10881, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨59, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-752629) 33554432, #[(⟨5, 59, 0, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 694, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01131, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05107, ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v06099, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05531, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06451, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v08252, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08690, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08370, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08948, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09525, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v09636, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v09651, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v10238, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10363, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10632, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10647, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10881, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨59, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-414823) 33554432, #[(⟨5, 59, 0, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 1, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 694, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01132, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05077, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05509, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06079, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06422, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08237, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v08355, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08668, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08926, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09525, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v09636, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v09651, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v10238, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10363, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10632, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10647, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10881, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (56755) 33554432, #[(⟨5, 31, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 767, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 927, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00939, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03852, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04148, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04171, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04662, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04878, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05731, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05776, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06907, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04878, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05731, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05776, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06907, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07353, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07946, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07977, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08194, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-300985) 67108864, #[(⟨5, 31, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 958, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00935, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03990, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04148, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04582, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04662, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05530, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05731, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v06707, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06907, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05530, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05731, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v06707, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06907, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07746, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07946, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08104, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08194, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows02224
end
