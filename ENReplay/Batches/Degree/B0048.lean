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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P004
public import ENReplay.Keys.P009
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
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
public import ENReplay.Keys.P010
public import ENReplay.Keys.P016

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows03072

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨254, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-3989645) 67108864, #[(⟨6, 254, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04335, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16067, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16110, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v17169, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17394, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17181, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17401, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19269, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19813, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17181, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17401, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19269, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19813, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19276, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19821, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20900, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21049, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17485, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17575, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20284, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20560, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20291, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20568, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21198, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21312, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20291, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20568, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21198, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21312, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21206, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21321, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21405, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21470, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨254, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (6109825659660146707217949073656815) 4618791444581972995622963851856707584, #[(⟨6, 254, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04334, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16091, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v16110, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v17323, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17394, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17330, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17401, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19729, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19813, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17330, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17401, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19729, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19813, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19737, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19821, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21028, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21049, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17543, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17575, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20464, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20560, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20472, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20568, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21277, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21312, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20472, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20568, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21277, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21312, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21283, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21321, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21436, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21470, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨254, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (417109206023609230678638368295106979) 13856374333745918986868891555570122752, #[(⟨6, 254, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2938, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15292, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04333, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17058, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17169, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17323, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17394, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19201, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19269, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19729, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19813, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19201, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19269, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19729, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19813, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v20884, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20900, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21028, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21049, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20206, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20284, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20464, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20560, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v21169, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21198, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21277, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21312, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21169, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21198, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21277, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21312, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21388, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21405, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21436, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21470, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨254, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (3238215) 67108864, #[(⟨6, 254, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2938, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04332, ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v17064, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17181, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17330, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17401, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19201, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19269, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19729, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19813, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19208, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19276, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19737, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19821, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20884, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20900, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21028, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21049, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20213, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20291, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20472, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20568, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21169, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21198, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21277, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21312, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21174, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21206, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21283, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21321, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21388, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21405, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21436, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21470, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowDirectOK pattern3 sizeOK3 3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (3238215) 67108864, #[(⟨6, 254, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2938, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨254, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (454819560095311635407418275688064853) 13856374333745918986868891555570122752, #[(⟨6, 254, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3898, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7932, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04331, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17453, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17485, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17543, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17575, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20206, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20284, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20464, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20560, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20213, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20291, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20472, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20568, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21169, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21198, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21277, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21312, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20213, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20291, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20472, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20568, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21169, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21198, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21277, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21312, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21174, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21206, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21283, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21321, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21388, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21405, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21436, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21470, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowDirectOK pattern5 sizeOK5 5 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨126, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1277449) 67108864, #[(⟨5, 126, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01736, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04341, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04461, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v07735, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08089, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07807, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08122, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v11141, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11550, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07807, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v08122, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v11141, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11550, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11188, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11587, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11814, ⟨#[2, 0, 3, 4, 5, 1], #[1, 5, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11897, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (259287) 33554432, #[(⟨5, 126, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01737, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04340, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04461, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v07734, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08089, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07806, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08122, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v11140, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11550, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07806, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v08122, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v11140, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11550, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11187, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11587, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11812, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11897, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-2584845) 67108864, #[(⟨5, 126, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 954, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2014, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4060, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4061, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01735, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07424, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07734, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07735, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08089, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v10935, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v11140, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11141, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11550, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10935, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v11140, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11141, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11550, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11766, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v11812, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11814, ⟨#[2, 0, 3, 4, 5, 1], #[1, 5, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11897, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1688527) 67108864, #[(⟨5, 126, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4061, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01734, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07456, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v07806, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v07807, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08122, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v10935, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v11140, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11141, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11550, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10966, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11187, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11188, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11587, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11766, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v11812, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11814, ⟨#[2, 0, 3, 4, 5, 1], #[1, 5, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11897, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowDirectOK pattern9 sizeOK9 3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1688527) 67108864, #[(⟨5, 126, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4061, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-505) 8388608, #[(⟨6, 254, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04341, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16068, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16111, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v17170, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17395, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17183, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17403, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19270, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19815, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17183, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17403, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19270, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19815, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19278, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19824, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20903, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21053, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17490, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17582, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20286, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20563, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20299, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20578, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21202, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21317, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20299, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20578, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21202, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21317, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21210, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21326, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21409, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21471, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1271615774199633575663396984521) 20282409603651670423947251286016, #[(⟨6, 254, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04340, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16092, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v16111, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v17324, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17395, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17333, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17403, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19731, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19815, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17333, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17403, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19731, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19815, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19740, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19824, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21030, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21053, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17549, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17582, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20467, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20563, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20482, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20578, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21279, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21317, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20482, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20578, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21279, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21317, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21288, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21326, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21437, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21471, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (3306471) 67108864, #[(⟨6, 254, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2938, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15292, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04339, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17059, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17170, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17324, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17395, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19202, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19270, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19731, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19815, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19202, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19270, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19731, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19815, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v20885, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20903, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21030, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21053, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20208, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20286, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20467, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20563, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v21170, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21202, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21279, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21317, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21170, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21202, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21279, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21317, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21392, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21409, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21437, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21471, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (996409) 16777216, #[(⟨6, 254, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2938, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04338, ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v17066, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17183, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17333, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17403, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19202, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19270, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19731, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19815, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19210, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19278, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19740, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19824, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20885, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20903, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21030, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21053, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20221, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20299, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20482, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20578, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21170, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21202, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21279, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21317, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21178, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21210, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21288, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21326, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21392, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21409, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21437, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21471, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowDirectOK pattern14 sizeOK14 3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (996409) 16777216, #[(⟨6, 254, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2938, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows03072
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03088

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (188486555213851571174687228287119827) 1539597148193990998540987950618902528, #[(⟨6, 254, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3898, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7932, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04337, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17458, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17490, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17549, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17582, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20208, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20286, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20467, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20563, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20221, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20299, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20482, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20578, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21170, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21202, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21279, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21317, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20221, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20299, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20482, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20578, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21170, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21202, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21279, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21317, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21178, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21210, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21288, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21326, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21392, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21409, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21437, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21471, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowDirectOK pattern0 sizeOK0 5 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨126, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-642835) 67108864, #[(⟨5, 126, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01749, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04348, ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v04465, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v07800, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08099, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07742, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08100, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v11148, ⟨#[1, 0, 4, 3, 5, 2], #[1, 0, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11555, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07814, ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩), (EN.Certificate.SharedKeys.v08126, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v11182, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11561, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11155, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11562, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11821, ⟨#[2, 0, 4, 3, 5, 1], #[1, 5, 0, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11902, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-2220413) 67108864, #[(⟨5, 126, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01750, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04347, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04465, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v07741, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08099, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07799, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08100, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v11147, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11555, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07813, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v08126, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v11154, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11561, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11181, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11562, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11819, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11902, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-5609987) 67108864, #[(⟨5, 126, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 954, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4061, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01747, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07431, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v07799, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v07742, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08100, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v10948, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v11147, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11148, ⟨#[1, 0, 4, 3, 5, 2], #[1, 0, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11555, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10955, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11181, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11155, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11562, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11771, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v11819, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11821, ⟨#[2, 0, 4, 3, 5, 1], #[1, 5, 0, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11902, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (395025) 16777216, #[(⟨5, 126, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 954, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4061, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01748, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07430, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07741, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07800, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08099, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v10948, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v11147, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11148, ⟨#[1, 0, 4, 3, 5, 2], #[1, 0, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11555, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10954, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11154, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11182, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11561, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11771, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v11819, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11821, ⟨#[2, 0, 4, 3, 5, 1], #[1, 5, 0, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11902, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-928373) 16777216, #[(⟨5, 126, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4061, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01746, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07461, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07813, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07814, ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩), (EN.Certificate.SharedKeys.v08126, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v10954, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11154, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11182, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11561, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10955, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11181, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11155, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11562, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11771, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v11819, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11821, ⟨#[2, 0, 4, 3, 5, 1], #[1, 5, 0, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11902, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 4 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (345662830398054163275087509229) 2535301200456458802993406410752, #[(⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04348, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16069, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16112, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v17171, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17397, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17182, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17402, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19271, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19816, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17184, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17404, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19272, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19817, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19277, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19823, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20904, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21054, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17491, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17583, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20287, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20564, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20298, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20577, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21203, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21318, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20300, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20579, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21204, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21319, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21209, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21325, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21410, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21472, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-3754873241410908963894132723917) 20282409603651670423947251286016, #[(⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04347, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16093, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v16112, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v17326, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17397, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17331, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17402, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19732, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19816, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17334, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17404, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19733, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19817, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19739, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19823, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21031, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21054, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17550, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17583, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20468, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20564, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20481, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20577, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21280, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21318, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20483, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20579, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21281, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21319, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21287, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21325, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21438, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21472, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (4573496363417749724989958577) 277298568799925181577403826176, #[(⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2938, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04346, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17060, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17171, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17326, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17397, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19203, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19271, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19732, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19816, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19204, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19272, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19733, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19817, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v20886, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20904, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21031, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21054, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20209, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20287, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20468, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20564, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v21171, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21203, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21280, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21318, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21172, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21204, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21281, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21319, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21393, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21410, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21438, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21472, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (10373263) 67108864, #[(⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2938, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04345, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17065, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17182, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17331, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17402, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19203, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19271, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19732, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19816, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19209, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19277, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19739, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19823, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20886, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20904, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21031, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21054, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20220, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20298, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20481, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20577, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21171, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21203, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21280, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21318, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21177, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21209, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21287, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21325, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21393, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21410, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21438, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21472, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (1457613) 67108864, #[(⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2938, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04344, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17067, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17184, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17334, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17404, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19204, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19272, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19733, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19817, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19209, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19277, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19739, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19823, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20886, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20904, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21031, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21054, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20222, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20300, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20483, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20579, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21172, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21204, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21281, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21319, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21177, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21209, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21287, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21325, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21393, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21410, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21438, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21472, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (7053075) 67108864, #[(⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3898, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04343, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17459, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17491, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17550, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17583, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20209, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20287, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20468, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20564, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20220, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20298, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20481, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20577, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21171, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21203, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21280, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21318, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20222, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20300, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20483, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20579, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21172, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21204, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21281, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21319, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21177, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21209, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21287, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21325, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21393, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21410, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21438, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21472, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowDirectOK pattern11 sizeOK11 5 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨254, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (354969098155935490093929159086615537) 8096088876670429979786176401336434688, #[(⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3070, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7102, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7166, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15293, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7934, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15805, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15869, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16317, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04353, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16070, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16113, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v17186, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17406, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17186, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17406, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19280, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19826, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17186, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17406, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19280, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19826, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19280, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19826, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20905, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21055, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17483, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17574, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20290, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20567, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20290, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20567, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21211, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21327, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20290, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20567, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21211, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21327, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21211, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21327, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21411, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21473, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨254, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1441547393899263389073440179465439729) 12144133315005644969679264602004652032, #[(⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3070, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7164, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7166, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15356, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7934, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15869, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04352, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16095, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v16113, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v17336, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17406, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17336, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17406, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19742, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19826, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17336, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17406, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19742, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19826, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19742, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19826, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21032, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21055, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17542, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17574, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20471, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20567, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20471, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20567, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21282, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21327, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20471, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20567, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21282, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21327, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21282, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21327, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21439, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21473, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨254, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-353240793669900454136728640965507879) 12144133315005644969679264602004652032, #[(⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2938, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15292, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04351, ⟨#[0, 1, 4, 3, 2, 5], #[0, 1, 4, 3, 2, 5]⟩), (EN.Certificate.SharedKeys.v17069, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17186, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17336, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17406, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19212, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19280, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19742, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19826, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19212, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19280, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19742, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19826, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v20887, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20905, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21032, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21055, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20212, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20290, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20471, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20567, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v21173, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21211, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21282, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21327, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21173, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21211, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21282, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21327, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21394, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21411, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21439, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21473, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowDirectOK pattern14 sizeOK14 2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-976009) 33554432, #[(⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2938, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15292, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows03088
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03104

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨254, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-976009) 33554432, #[(⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2938, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15292, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04351, ⟨#[0, 1, 4, 3, 2, 5], #[0, 1, 4, 3, 2, 5]⟩), (EN.Certificate.SharedKeys.v17069, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17186, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17336, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17406, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19212, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19280, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19742, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19826, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19212, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19280, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19742, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19826, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v20887, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20905, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21032, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21055, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20212, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20290, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20471, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20567, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v21173, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21211, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21282, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21327, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21173, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21211, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21282, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21327, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21394, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21411, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21439, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21473, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨254, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (492537781067700523430589640595588219) 48576533260022579878717058408018608128, #[(⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3898, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7870, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7932, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7934, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15804, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15805, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15869, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 16316, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04350, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17452, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17483, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17542, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17574, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20212, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20290, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20471, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20567, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20212, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20290, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20471, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20567, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21173, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21211, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21282, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21327, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20212, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20290, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20471, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20567, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21173, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21211, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21282, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21327, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21173, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21211, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21282, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21327, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21394, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21411, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21439, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21473, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨254, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (2193551) 33554432, #[(⟨6, 254, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04359, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16072, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16114, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v17187, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17407, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17188, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17408, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19281, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19828, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17188, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17408, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19281, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19828, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19282, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19829, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20907, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21058, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17486, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17577, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20292, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20570, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20293, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20571, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21214, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21331, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20293, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20571, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21214, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21331, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21215, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21332, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21413, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21474, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨254, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1622604311043478413995482664891) 10141204801825835211973625643008, #[(⟨6, 254, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04358, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16094, ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16114, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v17337, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17407, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17339, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17408, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19744, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19828, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17339, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17408, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19744, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19828, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19745, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19829, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21034, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21058, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17545, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17577, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20474, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20570, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20475, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20571, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21285, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21331, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20475, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20571, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21285, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21331, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21286, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21332, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21440, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21474, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨254, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (3891940108084637622481107196842707) 15333501660360662840504121972228096, #[(⟨6, 254, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2938, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15292, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04357, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17070, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17187, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17337, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17407, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19213, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19281, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19744, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19828, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19213, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19281, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19744, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19828, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v20888, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20907, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21034, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21058, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20214, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20292, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20474, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20570, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v21175, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21214, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21285, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21331, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21175, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21214, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21285, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21331, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21396, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21413, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21440, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21474, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨254, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (4977937) 67108864, #[(⟨6, 254, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2938, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04356, ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v17071, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17188, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17339, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17408, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19213, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19281, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19744, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19828, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19214, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19282, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19745, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19829, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20888, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20907, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21034, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21058, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20215, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20293, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20475, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20571, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21175, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21214, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21285, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21331, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21176, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21215, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21286, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21332, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21396, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21413, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21440, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21474, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowDirectOK pattern5 sizeOK5 3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (4977937) 67108864, #[(⟨6, 254, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2938, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨254, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (432088541713031138448267079304849) 7666750830180331420252060986114048, #[(⟨6, 254, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3898, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7932, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04355, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17454, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17486, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17545, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17577, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20214, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20292, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20474, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20570, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20215, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20293, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20475, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20571, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21175, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21214, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21285, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21331, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20215, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20293, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20475, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20571, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21175, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21214, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21285, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21331, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21176, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21215, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21286, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21332, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21396, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21413, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21440, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21474, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowDirectOK pattern7 sizeOK7 5 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨126, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-2066049) 33554432, #[(⟨5, 126, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01704, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04365, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04451, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v07827, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08071, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07847, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08111, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v11202, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11530, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07847, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v08111, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v11202, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11530, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11235, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11581, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11826, ⟨#[2, 1, 3, 4, 5, 0], #[5, 1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11885, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (1526227) 67108864, #[(⟨5, 126, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01708, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04322, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04451, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v07715, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08071, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07786, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08111, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v11120, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11530, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07786, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v08111, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v11120, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11530, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11174, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11581, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11790, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11885, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (166887) 33554432, #[(⟨5, 126, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 954, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2014, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4060, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01703, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07411, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07715, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07827, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08071, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v10931, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v11120, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11202, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11530, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10931, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v11120, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11202, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11530, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11762, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v11790, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11826, ⟨#[2, 1, 3, 4, 5, 0], #[5, 1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11885, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (910283) 67108864, #[(⟨5, 126, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01702, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07443, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v07786, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v07847, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08111, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v10931, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v11120, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11202, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11530, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10960, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11174, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11235, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11581, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11762, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v11790, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11826, ⟨#[2, 1, 3, 4, 5, 0], #[5, 1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11885, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowDirectOK pattern11 sizeOK11 3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (910283) 67108864, #[(⟨5, 126, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨254, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-10960866437855962668275733475) 10141204801825835211973625643008, #[(⟨6, 254, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04365, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16073, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16115, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v17190, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17410, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17193, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17414, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19284, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19835, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17193, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17414, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19284, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19835, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19289, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19840, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20912, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21066, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17493, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17588, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20303, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20587, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20307, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20591, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21225, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21347, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20307, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20591, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21225, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21347, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21228, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21350, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21414, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21475, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨254, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-395697) 8388608, #[(⟨6, 254, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04364, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16089, ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16115, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v17341, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17410, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17348, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17414, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19751, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19835, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17348, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17414, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19751, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19835, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19756, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19840, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21037, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21066, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17547, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17588, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20491, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20587, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20495, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20591, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21292, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21347, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20495, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20591, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21292, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21347, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21298, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21350, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21441, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21475, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨254, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (1671067) 67108864, #[(⟨6, 254, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2938, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15292, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04363, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17073, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17190, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17341, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17410, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19216, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19284, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19751, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19835, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19216, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19284, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19751, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19835, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v20889, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20912, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21037, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21066, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20225, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20303, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20491, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20587, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v21179, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21225, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21292, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21347, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21179, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21225, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21292, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21347, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21397, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21414, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21441, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21475, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows03104
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03120

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨254, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (30137) 524288, #[(⟨6, 254, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2938, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04362, ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v17076, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17193, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17348, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17414, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19216, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19284, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19751, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19835, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19221, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19289, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19756, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19840, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20889, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20912, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21037, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21066, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20229, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20307, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20495, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20591, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21179, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21225, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21292, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21347, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21185, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21228, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21298, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21350, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21397, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21414, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21441, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21475, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowDirectOK pattern0 sizeOK0 3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (30137) 524288, #[(⟨6, 254, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2938, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨254, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-6476239) 67108864, #[(⟨6, 254, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3898, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7932, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04361, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17461, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17493, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17547, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17588, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20225, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20303, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20491, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20587, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20229, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20307, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20495, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20591, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21179, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21225, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21292, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21347, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20229, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20307, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20495, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20591, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21179, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21225, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21292, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21347, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21185, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21228, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21298, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21350, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21397, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21414, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21441, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21475, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (911723) 67108864, #[(⟨5, 126, 1, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01720, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04371, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04456, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v07834, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08083, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07834, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08083, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v11208, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11536, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07853, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v08116, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v11215, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11543, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11215, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11543, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11831, ⟨#[2, 1, 3, 4, 5, 0], #[5, 1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11891, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-3144265) 67108864, #[(⟨5, 126, 1, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01724, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04328, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04456, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v07728, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08083, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07728, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08083, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v11126, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11536, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07792, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v08116, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v11133, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11543, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11133, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11543, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11796, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11891, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (2782809) 67108864, #[(⟨5, 126, 1, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 954, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01719, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v07418, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07728, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07834, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08083, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v10937, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11126, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11208, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11536, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10944, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11133, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11215, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11543, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11767, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11796, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11831, ⟨#[2, 1, 3, 4, 5, 0], #[5, 1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11891, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowDirectOK pattern5 sizeOK5 2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (2782809) 67108864, #[(⟨5, 126, 1, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 954, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨126, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (713137) 33554432, #[(⟨5, 126, 1, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4060, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01718, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07449, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07792, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07853, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v08116, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v10944, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11133, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11215, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11543, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10944, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11133, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11215, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11543, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11767, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11796, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11831, ⟨#[2, 1, 3, 4, 5, 0], #[5, 1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11891, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 4 ⟨254, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (159408584671432643575097866852941349) 6928187166872959493434445777785061376, #[(⟨6, 254, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15293, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16317, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04371, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16074, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16116, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v17191, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17412, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17191, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17412, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19285, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19836, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17194, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17415, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19286, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19837, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19286, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19837, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20913, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21067, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17494, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17589, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20304, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20588, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20304, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20588, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21226, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21348, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20308, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20592, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21227, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21349, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21227, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21349, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21415, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21476, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨254, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-672245) 8388608, #[(⟨6, 254, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1022, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15356, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04370, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16090, ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16116, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩), (EN.Certificate.SharedKeys.v17343, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17412, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17343, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17412, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19752, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19836, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17349, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17415, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19753, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19837, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19753, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19837, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21038, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21067, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17548, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17589, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20492, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20588, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20492, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20588, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21293, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21348, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20496, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20592, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21294, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21349, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21294, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21349, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21442, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21476, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨254, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (1515207779562611606965919134529674783) 13856374333745918986868891555570122752, #[(⟨6, 254, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2938, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04369, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17074, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17191, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17343, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17412, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19217, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19285, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19752, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19836, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19218, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19286, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19753, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19837, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v20890, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20913, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21038, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21067, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20226, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20304, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20492, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20588, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v21180, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21226, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21293, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21348, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21181, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21227, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21294, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21349, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21398, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21415, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21442, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21476, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowDirectOK pattern10 sizeOK10 2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (7338423) 67108864, #[(⟨6, 254, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2938, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨254, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (1317119) 33554432, #[(⟨6, 254, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2938, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15292, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04368, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17077, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17194, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17349, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17415, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19218, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19286, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19753, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19837, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19218, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19286, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19753, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19837, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20890, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20913, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21038, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21067, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20230, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20308, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20496, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20592, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21181, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21227, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21294, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21349, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21181, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21227, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21294, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21349, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21398, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21415, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21442, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21476, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨254, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-634319966166968333419605503149252541) 13856374333745918986868891555570122752, #[(⟨6, 254, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 254, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 3898, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7932, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15868, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15805, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15868, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15869, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16317, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04367, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17462, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17494, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17548, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17589, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v20226, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20304, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20492, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20588, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20226, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20304, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20492, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20588, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v21180, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21226, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21293, ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21348, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20230, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20308, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20496, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20592, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21181, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21227, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21294, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21349, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21181, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21227, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21294, ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩), (EN.Certificate.SharedKeys.v21349, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21398, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21415, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21442, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21476, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1177961) 67108864, #[(⟨5, 127, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 1023, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -3), (⟨6, 2015, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 2047, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -3), (⟨6, 4063, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01757, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04376, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04468, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v07872, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08140, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07872, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08140, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v11261, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11610, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07872, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v08140, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v11261, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11610, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11261, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11610, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11836, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11907, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-223055) 33554432, #[(⟨5, 127, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -3), (⟨6, 1023, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -3), (⟨6, 2015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -3), (⟨6, 2047, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -3), (⟨6, 4063, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01758, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04375, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04468, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v07871, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08140, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07871, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08140, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v11260, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11610, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07871, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v08140, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v11260, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11610, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11260, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11610, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11835, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11907, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows03120
end
