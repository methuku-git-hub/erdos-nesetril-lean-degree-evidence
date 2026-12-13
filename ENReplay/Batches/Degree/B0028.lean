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
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part002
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
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P029
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import EN.Certificate.ReplayCatalogueKeys.Size5Part000
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayMin.Minimum2
public import ENReplay.Keys.P000

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows01792

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-375307) 16777216, #[(⟨5, 29, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 659, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00757, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04699, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v04755, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v04993, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05218, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05412, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v05542, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06211, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06463, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07014, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07132, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07410, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07500, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07566, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07650, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07825, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08025, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (1069435) 67108864, #[(⟨5, 29, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 122, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 762, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 701, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 763, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 956, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00758, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03900, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04071, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04495, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04564, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05412, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v05542, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06211, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06463, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05412, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v05542, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06211, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06463, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07566, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07650, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07825, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08025, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 4 ⟨121, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1413806735556894457820441489768823971) 48576533260022579878717058408018608128, #[(⟨6, 121, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 249, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2547, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6579, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2545, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 7091, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7155, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6641, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7805, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03875, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v15956, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16022, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16260, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16437, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16260, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16437, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17667, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17751, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16398, ⟨#[1, 0, 5, 6, 2, 4, 3], #[1, 0, 4, 6, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v16437, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v18019, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18406, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18019, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18406, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18993, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19474, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16398, ⟨#[1, 0, 5, 6, 4, 2, 3], #[1, 0, 5, 6, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v16437, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v18019, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18406, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18019, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18406, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18993, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19474, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17732, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v17751, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19435, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19474, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19435, ⟨#[2, 0, 6, 5, 3, 4, 1], #[1, 6, 0, 4, 5, 3, 2]⟩), (EN.Certificate.SharedKeys.v19474, ⟨#[2, 0, 6, 5, 3, 4, 1], #[1, 6, 0, 4, 5, 3, 2]⟩), (EN.Certificate.SharedKeys.v19971, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19993, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨121, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-976591) 33554432, #[(⟨6, 121, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 249, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2547, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6641, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2421, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 7154, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7155, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6579, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7805, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03875, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v15956, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16022, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16260, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16437, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16260, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16437, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17667, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17751, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16398, ⟨#[1, 0, 5, 6, 2, 4, 3], #[1, 0, 4, 6, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v16437, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v18019, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18406, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18019, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18406, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18993, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19474, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16398, ⟨#[1, 0, 5, 6, 4, 2, 3], #[1, 0, 5, 6, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v16437, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v18019, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18406, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18019, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18406, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18993, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19474, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17732, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v17751, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19435, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19474, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19435, ⟨#[2, 0, 6, 5, 3, 4, 1], #[1, 6, 0, 4, 5, 3, 2]⟩), (EN.Certificate.SharedKeys.v19474, ⟨#[2, 0, 6, 5, 3, 4, 1], #[1, 6, 0, 4, 5, 3, 2]⟩), (EN.Certificate.SharedKeys.v19971, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19993, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨121, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (75551567364566981953577428364374981) 12144133315005644969679264602004652032, #[(⟨6, 121, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2417, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7090, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7091, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7154, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7155, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7804, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7807, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03874, ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩), (EN.Certificate.SharedKeys.v16214, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16260, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16398, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16437, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17653, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17667, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17732, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17751, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17975, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18019, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18019, ⟨#[1, 0, 4, 6, 3, 5, 2], #[1, 0, 6, 4, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v18406, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18962, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18993, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19435, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19474, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17975, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18019, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18019, ⟨#[1, 0, 4, 6, 5, 3, 2], #[1, 0, 6, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v18406, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18962, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18993, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19435, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19474, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18962, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19435, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v18993, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19474, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19947, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19971, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19971, ⟨#[2, 1, 5, 6, 3, 4, 0], #[6, 1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19993, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowDirectOK pattern4 sizeOK4 2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (417497) 67108864, #[(⟨6, 121, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2417, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7090, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7091, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7154, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7155, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7804, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7807, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨121, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (417497) 67108864, #[(⟨6, 121, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2417, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7090, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7091, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7154, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7155, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 6577, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7807, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03874, ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩), (EN.Certificate.SharedKeys.v16214, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16260, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16398, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16437, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17653, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17667, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17732, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17751, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17975, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18019, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18019, ⟨#[1, 0, 4, 6, 3, 5, 2], #[1, 0, 6, 4, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v18406, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18962, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18993, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19435, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19474, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17975, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18019, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18019, ⟨#[1, 0, 4, 6, 5, 3, 2], #[1, 0, 6, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v18406, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18962, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18993, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19435, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19474, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18962, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19435, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v18993, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19474, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19947, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19971, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19971, ⟨#[2, 1, 5, 6, 3, 4, 0], #[6, 1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19993, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowDirectOK pattern6 sizeOK6 2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (417497) 67108864, #[(⟨6, 121, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2417, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7090, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7091, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7154, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7155, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 6577, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7807, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[1, 0, 2]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (517033) 16777216, #[(⟨3, 3, 0, 1, #[1, 0, 2]⟩, 1), (⟨3, 3, 0, 1, #[2, 0, 2]⟩, -1), (⟨4, 7, 0, 1, #[1, 0, 2, 0]⟩, -1), (⟨4, 15, 0, 2, #[1, 2, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[1, 0, 0, 2]⟩, -1), (⟨4, 31, 1, 2, #[1, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00064, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00155, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00350, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00357, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v00625, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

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
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[1, 0, 2]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1703501) 33554432, #[(⟨3, 3, 0, 1, #[1, 0, 2]⟩, 1), (⟨3, 3, 0, 1, #[1, 0, 3]⟩, -1), (⟨4, 13, 0, 2, #[1, 2, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[1, 2, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[1, 0, 0, 2]⟩, -1), (⟨4, 31, 1, 2, #[1, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00059, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00209, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v00357, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v00504, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (EN.Certificate.SharedKeys.v00625, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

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
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[1, 0, 2]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-5345857) 67108864, #[(⟨3, 3, 0, 1, #[1, 0, 2]⟩, 1), (⟨3, 3, 0, 1, #[1, 1, 2]⟩, -1), (⟨4, 13, 0, 2, #[1, 0, 0, 2]⟩, -1), (⟨4, 15, 0, 2, #[1, 0, 0, 2]⟩, -1), (⟨4, 30, 1, 2, #[1, 0, 0, 2]⟩, -1), (⟨4, 31, 1, 2, #[1, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00061, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00202, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00350, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00504, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (EN.Certificate.SharedKeys.v00625, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-2341749) 33554432, #[(⟨4, 13, 0, 2, #[1, 1, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[2, 1, 0, 0]⟩, -1), (⟨5, 29, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00213, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00784, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01160, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01327, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02084, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01883, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02126, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02658, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v03047, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-10572087) 67108864, #[(⟨4, 13, 0, 2, #[1, 1, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[1, 2, 0, 0]⟩, -1), (⟨5, 29, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00209, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00800, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v01160, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01862, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02084, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01348, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (EN.Certificate.SharedKeys.v02126, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02713, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (EN.Certificate.SharedKeys.v03047, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1167515) 67108864, #[(⟨4, 13, 0, 2, #[1, 1, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[1, 1, 1, 0]⟩, -1), (⟨5, 58, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 185, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00208, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01036, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v01327, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v01862, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02084, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v02536, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v02658, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v02713, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (EN.Certificate.SharedKeys.v03047, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-179447) 33554432, #[(⟨4, 13, 0, 2, #[1, 1, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[1, 1, 0, 1]⟩, -1), (⟨5, 58, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 185, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00207, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01049, ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩), (EN.Certificate.SharedKeys.v01883, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v01348, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (EN.Certificate.SharedKeys.v02126, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02536, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v02658, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v02713, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (EN.Certificate.SharedKeys.v03047, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨29, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-180127) 33554432, #[(⟨5, 29, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 121, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 695, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 954, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 763, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 958, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00796, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03881, ⟨#[1, 0, 4, 2, 3, 5], #[1, 0, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v03996, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04507, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04588, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05007, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v05253, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v06253, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06505, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05007, ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩), (EN.Certificate.SharedKeys.v05253, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v06253, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06505, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07435, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07525, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07838, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08038, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows01792
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01808

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (1190373) 67108864, #[(⟨5, 29, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 61, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 695, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 923, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 763, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 957, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00800, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03809, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v03996, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04089, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04588, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04774, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05253, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05577, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06505, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04774, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05253, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05577, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06505, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07152, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07525, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07674, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08038, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1540641) 33554432, #[(⟨5, 29, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 659, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00794, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04718, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v04774, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05007, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v05253, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05445, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v05577, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06253, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06505, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07034, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07152, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07435, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07525, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07590, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07674, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07838, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08038, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowDirectOK pattern1 sizeOK1 3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1540641) 33554432, #[(⟨5, 29, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 659, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (1030009) 67108864, #[(⟨5, 29, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 122, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 762, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 701, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 763, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 956, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00795, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03913, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04089, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04507, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04588, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05445, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v05577, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06253, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06505, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05445, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v05577, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06253, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06505, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07590, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07674, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07838, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08038, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (1889791) 67108864, #[(⟨4, 7, 0, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 7, 0, 1, #[1, 0, 2, 0]⟩, -1), (⟨5, 15, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 31, 2, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00155, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00743, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v00909, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v00918, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v01546, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00959, ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩), (EN.Certificate.SharedKeys.v01559, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v01566, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v01796, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (106235) 16777216, #[(⟨4, 7, 0, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 7, 0, 1, #[0, 0, 3, 0]⟩, -1), (⟨5, 29, 0, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00146, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00779, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v00918, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v01298, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01546, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01318, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v01566, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v01715, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01796, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (1543727) 67108864, #[(⟨4, 7, 0, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 7, 0, 1, #[0, 1, 2, 0]⟩, -1), (⟨5, 29, 0, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 62, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00149, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00770, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v00909, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01298, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01546, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01311, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v01559, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v01715, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01796, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-12607) 33554432, #[(⟨4, 7, 0, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 7, 0, 1, #[0, 0, 2, 1]⟩, -1), (⟨5, 29, 2, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 31, 2, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00145, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00825, ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩), (EN.Certificate.SharedKeys.v00959, ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩), (EN.Certificate.SharedKeys.v01311, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v01559, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v01318, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v01566, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v01715, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01796, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨29, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-4198549) 67108864, #[(⟨5, 29, 0, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 61, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00784, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03804, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v03984, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04083, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04576, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04762, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05232, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05549, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06470, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04768, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05239, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05556, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06477, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07139, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07507, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07657, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08032, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (495015) 16777216, #[(⟨5, 29, 0, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 121, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00779, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03880, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v03984, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04501, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04576, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04999, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05232, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v06218, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06470, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05006, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05239, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v06225, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06477, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07417, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07507, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07832, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08032, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-90711) 4194304, #[(⟨5, 29, 0, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 122, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00778, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03907, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04083, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04501, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04576, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05418, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05549, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06218, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06470, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05424, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v05556, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06225, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06477, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07573, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07657, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07832, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08032, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (1454663) 67108864, #[(⟨5, 29, 0, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 659, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00777, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04704, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v04762, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v04999, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05232, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05418, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05549, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06218, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06470, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07021, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07139, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07417, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07507, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07573, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07657, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07832, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08032, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (3685) 8388608, #[(⟨5, 29, 0, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 659, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00776, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04711, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v04768, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05006, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05239, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05424, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v05556, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06225, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06477, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07021, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07139, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07417, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07507, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07573, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07657, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07832, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08032, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 4 ⟨121, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-44524954436271321188552799476542403) 866023395859119936679305722223132672, #[(⟨6, 121, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 249, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2547, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6579, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6891, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7155, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7805, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03881, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15957, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16024, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16262, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16439, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16262, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16439, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17669, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17753, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16400, ⟨#[1, 0, 5, 6, 2, 4, 3], #[1, 0, 4, 6, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v16441, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v18021, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18408, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18021, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18408, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18994, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19475, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16401, ⟨#[1, 0, 5, 6, 4, 2, 3], #[1, 0, 5, 6, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v16442, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v18022, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18409, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18022, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18409, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18995, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19476, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17735, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v17755, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19441, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19480, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19441, ⟨#[2, 0, 6, 5, 3, 4, 1], #[1, 6, 0, 4, 5, 3, 2]⟩), (EN.Certificate.SharedKeys.v19480, ⟨#[2, 0, 6, 5, 3, 4, 1], #[1, 6, 0, 4, 5, 3, 2]⟩), (EN.Certificate.SharedKeys.v19972, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19994, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨121, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (1376735) 67108864, #[(⟨6, 121, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 249, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2547, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6641, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6891, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7154, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7154, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7155, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7805, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03880, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15958, ⟨#[1, 0, 4, 5, 2, 3, 6], #[1, 0, 4, 5, 2, 3, 6]⟩), (EN.Certificate.SharedKeys.v16024, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16399, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16439, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16399, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16439, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17733, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17753, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16263, ⟨#[1, 0, 5, 6, 2, 4, 3], #[1, 0, 4, 6, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v16441, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v18023, ⟨#[1, 0, 4, 6, 3, 5, 2], #[1, 0, 6, 4, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v18408, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18023, ⟨#[1, 0, 6, 4, 3, 5, 2], #[1, 0, 6, 4, 3, 5, 2]⟩), (EN.Certificate.SharedKeys.v18408, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19436, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19475, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16264, ⟨#[1, 0, 5, 6, 4, 2, 3], #[1, 0, 5, 6, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v16442, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v18024, ⟨#[1, 0, 4, 6, 5, 3, 2], #[1, 0, 6, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v18409, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18024, ⟨#[1, 0, 6, 4, 5, 3, 2], #[1, 0, 6, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v18409, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19437, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19476, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17670, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v17755, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v18998, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19480, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v18998, ⟨#[2, 0, 6, 5, 3, 4, 1], #[1, 6, 0, 4, 5, 3, 2]⟩), (EN.Certificate.SharedKeys.v19480, ⟨#[2, 0, 6, 5, 3, 4, 1], #[1, 6, 0, 4, 5, 3, 2]⟩), (EN.Certificate.SharedKeys.v19973, ⟨#[2, 1, 5, 6, 3, 4, 0], #[6, 1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19994, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨121, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (39551888218947687735708502026896051) 866023395859119936679305722223132672, #[(⟨6, 121, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2417, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03879, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16215, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16262, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16399, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16439, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17654, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17669, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17733, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17753, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17976, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18021, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18023, ⟨#[1, 0, 4, 6, 3, 5, 2], #[1, 0, 6, 4, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v18408, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18963, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18994, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19436, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19475, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17977, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18022, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18024, ⟨#[1, 0, 4, 6, 5, 3, 2], #[1, 0, 6, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v18409, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18964, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18995, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19437, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19476, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18967, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19441, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v18998, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19480, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19948, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19972, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19973, ⟨#[2, 1, 5, 6, 3, 4, 0], #[6, 1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19994, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows01808
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01824

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨121, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (3064909) 67108864, #[(⟨6, 121, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2417, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03879, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16215, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16262, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16399, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16439, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17654, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17669, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17733, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17753, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17976, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18021, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18023, ⟨#[1, 0, 4, 6, 3, 5, 2], #[1, 0, 6, 4, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v18408, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18963, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18994, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19436, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19475, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17977, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18022, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18024, ⟨#[1, 0, 4, 6, 5, 3, 2], #[1, 0, 6, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v18409, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18964, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18995, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19437, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19476, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18967, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19441, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v18998, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19480, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19948, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19972, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19973, ⟨#[2, 1, 5, 6, 3, 4, 0], #[6, 1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19994, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨121, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-81330625921448175152122562275757281) 13856374333745918986868891555570122752, #[(⟨6, 121, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2417, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6891, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7090, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7154, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7155, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7804, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03878, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16216, ⟨#[1, 0, 5, 6, 2, 4, 3], #[1, 0, 4, 6, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v16400, ⟨#[1, 0, 5, 6, 2, 4, 3], #[1, 0, 4, 6, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v16263, ⟨#[1, 0, 5, 6, 2, 4, 3], #[1, 0, 4, 6, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v16441, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v17976, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18021, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18023, ⟨#[1, 0, 4, 6, 3, 5, 2], #[1, 0, 6, 4, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v18408, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v17976, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18021, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18023, ⟨#[1, 0, 6, 4, 3, 5, 2], #[1, 0, 6, 4, 3, 5, 2]⟩), (EN.Certificate.SharedKeys.v18408, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18963, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18994, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19436, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19475, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17655, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v17735, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v17670, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v17755, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v18967, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19441, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v18998, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19480, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v18967, ⟨#[2, 0, 6, 5, 3, 4, 1], #[1, 6, 0, 4, 5, 3, 2]⟩), (EN.Certificate.SharedKeys.v19441, ⟨#[2, 0, 6, 5, 3, 4, 1], #[1, 6, 0, 4, 5, 3, 2]⟩), (EN.Certificate.SharedKeys.v18998, ⟨#[2, 0, 6, 5, 3, 4, 1], #[1, 6, 0, 4, 5, 3, 2]⟩), (EN.Certificate.SharedKeys.v19480, ⟨#[2, 0, 6, 5, 3, 4, 1], #[1, 6, 0, 4, 5, 3, 2]⟩), (EN.Certificate.SharedKeys.v19948, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19972, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19973, ⟨#[2, 1, 5, 6, 3, 4, 0], #[6, 1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19994, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨121, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (1318555) 67108864, #[(⟨6, 121, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2417, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7090, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7154, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7155, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7804, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03877, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16217, ⟨#[1, 0, 5, 6, 4, 2, 3], #[1, 0, 5, 6, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v16401, ⟨#[1, 0, 5, 6, 4, 2, 3], #[1, 0, 5, 6, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v16264, ⟨#[1, 0, 5, 6, 4, 2, 3], #[1, 0, 5, 6, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v16442, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v17977, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18022, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18024, ⟨#[1, 0, 4, 6, 5, 3, 2], #[1, 0, 6, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v18409, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v17977, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18022, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18024, ⟨#[1, 0, 6, 4, 5, 3, 2], #[1, 0, 6, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v18409, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18964, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18995, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19437, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19476, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17655, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v17735, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v17670, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v17755, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v18967, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19441, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v18998, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19480, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v18967, ⟨#[2, 0, 6, 5, 3, 4, 1], #[1, 6, 0, 4, 5, 3, 2]⟩), (EN.Certificate.SharedKeys.v19441, ⟨#[2, 0, 6, 5, 3, 4, 1], #[1, 6, 0, 4, 5, 3, 2]⟩), (EN.Certificate.SharedKeys.v18998, ⟨#[2, 0, 6, 5, 3, 4, 1], #[1, 6, 0, 4, 5, 3, 2]⟩), (EN.Certificate.SharedKeys.v19480, ⟨#[2, 0, 6, 5, 3, 4, 1], #[1, 6, 0, 4, 5, 3, 2]⟩), (EN.Certificate.SharedKeys.v19948, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19972, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19973, ⟨#[2, 1, 5, 6, 3, 4, 0], #[6, 1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19994, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 0 ⟨1, (0, 1), (0, 1), #[0, 2]⟩
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1387853) 8388608, #[(⟨2, 1, 0, 0, #[0, 2]⟩, 1), (⟨2, 1, 0, 0, #[0, 3]⟩, -1), (⟨3, 3, 0, 0, #[2, 0, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00003, ⟨#[0, 1], #[0, 1]⟩), (EN.Certificate.SharedKeys.v00037, ⟨#[1, 0, 2], #[1, 0, 2]⟩), (EN.Certificate.SharedKeys.v00078, ⟨#[0, 1, 2], #[0, 1, 2]⟩)]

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
  replayPatternAt 0 ⟨1, (0, 1), (0, 1), #[0, 2]⟩
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-3070777) 33554432, #[(⟨2, 1, 0, 0, #[0, 2]⟩, 1), (⟨2, 1, 0, 0, #[1, 2]⟩, -1), (⟨3, 3, 0, 0, #[0, 2, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00007, ⟨#[0, 1], #[0, 1]⟩), (EN.Certificate.SharedKeys.v00021, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00078, ⟨#[0, 1, 2], #[0, 1, 2]⟩)]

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
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[1, 0, 2]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-151243) 8388608, #[(⟨3, 3, 0, 0, #[1, 0, 2]⟩, 1), (⟨3, 3, 0, 0, #[2, 0, 2]⟩, -1), (⟨4, 7, 0, 0, #[1, 0, 0, 2]⟩, -1), (⟨4, 15, 2, 2, #[1, 0, 2, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 0, 0, 2]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00039, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00128, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00291, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00416, ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩), (EN.Certificate.SharedKeys.v00597, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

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
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[1, 0, 2]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-81959) 67108864, #[(⟨3, 3, 0, 0, #[1, 0, 2]⟩, 1), (⟨3, 3, 0, 0, #[1, 0, 3]⟩, -1), (⟨4, 13, 2, 2, #[1, 2, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[1, 0, 2, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 2, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00030, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00244, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v00416, ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩), (EN.Certificate.SharedKeys.v00485, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩), (EN.Certificate.SharedKeys.v00597, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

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
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[1, 0, 2]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (2697) 67108864, #[(⟨3, 3, 0, 0, #[1, 0, 2]⟩, 1), (⟨3, 3, 0, 0, #[1, 1, 2]⟩, -1), (⟨4, 13, 0, 0, #[0, 1, 2, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 0, 0, 2]⟩, -1), (⟨4, 30, 1, 1, #[0, 2, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00033, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00172, ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩), (EN.Certificate.SharedKeys.v00291, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00485, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩), (EN.Certificate.SharedKeys.v00597, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (260321) 16777216, #[(⟨4, 13, 2, 2, #[1, 1, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[2, 1, 0, 0]⟩, -1), (⟨5, 29, 2, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 185, 4, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00248, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00821, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01257, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01385, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v02163, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01973, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02258, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02734, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v03068, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-342467) 33554432, #[(⟨4, 13, 2, 2, #[1, 1, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[1, 2, 0, 0]⟩, -1), (⟨5, 29, 4, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00244, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00874, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v01257, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01915, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02163, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01427, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (EN.Certificate.SharedKeys.v02258, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02782, ⟨#[2, 1, 4, 3, 0], #[4, 1, 0, 3, 2]⟩), (EN.Certificate.SharedKeys.v03068, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-725839) 8388608, #[(⟨4, 13, 2, 2, #[1, 1, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[1, 1, 1, 0]⟩, -1), (⟨5, 58, 3, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00243, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01091, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v01385, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v01915, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02163, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v02520, ⟨#[3, 2, 1, 0, 4], #[3, 2, 1, 0, 4]⟩), (EN.Certificate.SharedKeys.v02734, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v02782, ⟨#[2, 1, 4, 3, 0], #[4, 1, 0, 3, 2]⟩), (EN.Certificate.SharedKeys.v03068, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1414907) 16777216, #[(⟨4, 13, 2, 2, #[1, 1, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[1, 1, 0, 1]⟩, -1), (⟨5, 58, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 185, 4, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00242, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01010, ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩), (EN.Certificate.SharedKeys.v01973, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v01427, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (EN.Certificate.SharedKeys.v02258, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02520, ⟨#[3, 2, 1, 0, 4], #[3, 2, 1, 0, 4]⟩), (EN.Certificate.SharedKeys.v02734, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v02782, ⟨#[2, 1, 4, 3, 0], #[4, 1, 0, 3, 2]⟩), (EN.Certificate.SharedKeys.v03068, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨29, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-683649) 33554432, #[(⟨5, 29, 4, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 4, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 121, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 695, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 954, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 633, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 763, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 958, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00870, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03887, ⟨#[1, 0, 4, 2, 3, 5], #[1, 0, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v04066, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04542, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04635, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05050, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v05393, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v06400, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06652, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05050, ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩), (EN.Certificate.SharedKeys.v05393, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v06400, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06652, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07472, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07562, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07864, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08064, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1983607) 33554432, #[(⟨5, 29, 4, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 4, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 61, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 695, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 923, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 763, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 957, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00874, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03832, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04066, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04119, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04635, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04838, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05393, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05682, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06652, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04838, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05393, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05682, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06652, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07212, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07562, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07709, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08064, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (364479) 33554432, #[(⟨5, 29, 4, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 4, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 659, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 700, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00868, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04744, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v04838, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05050, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v05393, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05480, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05682, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06400, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06652, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07094, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07212, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07472, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07562, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07625, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07709, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07864, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08064, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowDirectOK pattern14 sizeOK14 3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (364479) 33554432, #[(⟨5, 29, 4, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 4, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 659, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 700, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows01824
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01840

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨29, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1155601) 67108864, #[(⟨5, 29, 4, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 122, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 633, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 762, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 701, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 763, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 956, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00869, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03952, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04119, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04542, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04635, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05480, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05682, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06400, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06652, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05480, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v05682, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06400, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06652, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07625, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07709, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07864, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08064, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[1, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-2216971) 33554432, #[(⟨3, 3, 0, 0, #[1, 0, 0]⟩, 1), (⟨3, 3, 0, 0, #[2, 0, 0]⟩, -1), (⟨4, 7, 0, 0, #[1, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 0, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00037, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00126, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00289, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00411, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v00595, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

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
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[1, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-2741103) 67108864, #[(⟨3, 3, 0, 0, #[1, 0, 0]⟩, 1), (⟨3, 3, 0, 0, #[1, 1, 0]⟩, -1), (⟨4, 13, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00031, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00167, ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩), (EN.Certificate.SharedKeys.v00289, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00474, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩), (EN.Certificate.SharedKeys.v00595, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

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
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[1, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-6878987) 67108864, #[(⟨3, 3, 0, 0, #[1, 0, 0]⟩, 1), (⟨3, 3, 0, 0, #[1, 0, 1]⟩, -1), (⟨4, 13, 2, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00028, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00235, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v00411, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v00474, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩), (EN.Certificate.SharedKeys.v00595, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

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
  replayPatternAt 2 ⟨7, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-5285) 1048576, #[(⟨4, 7, 0, 0, #[0, 0, 0, 2]⟩, 1), (⟨4, 7, 0, 0, #[1, 0, 0, 2]⟩, -1), (⟨5, 15, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 31, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00128, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00728, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v00878, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v00943, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v01522, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00950, ⟨#[0, 3, 4, 2, 1], #[0, 4, 3, 1, 2]⟩), (EN.Certificate.SharedKeys.v01525, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v01625, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v01777, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨7, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1629953) 67108864, #[(⟨4, 7, 0, 0, #[0, 0, 0, 2]⟩, 1), (⟨4, 7, 0, 0, #[0, 0, 0, 3]⟩, -1), (⟨5, 29, 2, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00116, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00816, ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩), (EN.Certificate.SharedKeys.v00950, ⟨#[0, 3, 4, 2, 1], #[0, 4, 3, 1, 2]⟩), (EN.Certificate.SharedKeys.v01277, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v01525, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v01377, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v01625, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v01696, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01777, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨7, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1223381) 67108864, #[(⟨4, 7, 0, 0, #[0, 0, 0, 2]⟩, 1), (⟨4, 7, 0, 0, #[0, 1, 0, 2]⟩, -1), (⟨5, 29, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 31, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00121, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00751, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v00878, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01274, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01522, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01277, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v01525, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v01696, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01777, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨7, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1236503) 33554432, #[(⟨4, 7, 0, 0, #[0, 0, 0, 2]⟩, 1), (⟨4, 7, 0, 0, #[0, 0, 1, 2]⟩, -1), (⟨5, 29, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00118, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00804, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v00943, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v01274, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01522, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01377, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v01625, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v01696, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01777, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨29, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-2948881) 67108864, #[(⟨5, 29, 2, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 61, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00821, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03815, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04028, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04101, ⟨#[0, 3, 1, 4, 5, 2], #[0, 2, 5, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v04600, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04787, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05309, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05584, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06512, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04820, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05344, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05619, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06554, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07159, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07532, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07681, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08045, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1143851) 33554432, #[(⟨5, 29, 2, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 121, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 693, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00816, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03886, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04028, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04518, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04600, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05017, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05309, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v06260, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06512, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05049, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05344, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v06302, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06554, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07442, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07532, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07845, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08045, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (1750623) 67108864, #[(⟨5, 29, 2, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 122, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 633, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00815, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03926, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04101, ⟨#[0, 3, 1, 4, 5, 2], #[0, 2, 5, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v04518, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04600, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05411, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05584, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06260, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06512, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05451, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v05619, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06302, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06554, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07597, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07681, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07845, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08045, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (848127) 16777216, #[(⟨5, 29, 2, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 659, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00814, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04698, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v04787, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05017, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05309, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05411, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05584, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06260, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06512, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07041, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07159, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07442, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07532, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07597, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07681, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07845, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08045, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (821579) 67108864, #[(⟨5, 29, 2, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 659, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00813, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04730, ⟨#[0, 2, 3, 5, 1, 4], #[0, 4, 1, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v04820, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05049, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05344, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05451, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v05619, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06302, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06554, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07041, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07159, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07442, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07532, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07597, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07681, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07845, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08045, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 4 ⟨121, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-58333750677549919419255753061488647) 1734876187857949281382752086000664576, #[(⟨6, 121, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 249, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2547, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6579, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6891, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7155, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7805, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03887, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15959, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16029, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16271, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16450, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16271, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16450, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17672, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17757, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16408, ⟨#[1, 0, 5, 6, 2, 4, 3], #[1, 0, 4, 6, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v16460, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v18034, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18419, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18034, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18419, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18999, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19481, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16412, ⟨#[1, 0, 5, 6, 4, 2, 3], #[1, 0, 5, 6, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v16463, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v18040, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18425, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18040, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18425, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19004, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19487, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17745, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v17763, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19464, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19503, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19464, ⟨#[2, 0, 6, 5, 3, 4, 1], #[1, 6, 0, 4, 5, 3, 2]⟩), (EN.Certificate.SharedKeys.v19503, ⟨#[2, 0, 6, 5, 3, 4, 1], #[1, 6, 0, 4, 5, 3, 2]⟩), (EN.Certificate.SharedKeys.v19974, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19995, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨121, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1832463728855939956123889652129937319) 24288266630011289939358529204009304064, #[(⟨6, 121, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 249, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2547, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6641, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6891, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7154, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7154, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7155, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03886, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15962, ⟨#[1, 0, 4, 5, 2, 3, 6], #[1, 0, 4, 5, 2, 3, 6]⟩), (EN.Certificate.SharedKeys.v16029, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16403, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16450, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16403, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16450, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17737, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17757, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16276, ⟨#[1, 0, 5, 6, 2, 4, 3], #[1, 0, 4, 6, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v16460, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v18045, ⟨#[1, 0, 4, 6, 3, 5, 2], #[1, 0, 6, 4, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v18419, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18045, ⟨#[1, 0, 6, 4, 3, 5, 2], #[1, 0, 6, 4, 3, 5, 2]⟩), (EN.Certificate.SharedKeys.v18419, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19442, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19481, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16279, ⟨#[1, 0, 5, 6, 4, 2, 3], #[1, 0, 5, 6, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v16463, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v18049, ⟨#[1, 0, 4, 6, 5, 3, 2], #[1, 0, 6, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v18425, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18049, ⟨#[1, 0, 6, 4, 5, 3, 2], #[1, 0, 6, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v18425, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19448, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19487, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17675, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v17763, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19015, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19503, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19015, ⟨#[2, 0, 6, 5, 3, 4, 1], #[1, 6, 0, 4, 5, 3, 2]⟩), (EN.Certificate.SharedKeys.v19503, ⟨#[2, 0, 6, 5, 3, 4, 1], #[1, 6, 0, 4, 5, 3, 2]⟩), (EN.Certificate.SharedKeys.v19977, ⟨#[2, 1, 5, 6, 3, 4, 0], #[6, 1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19995, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨121, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (160069745409352880784913380527474165) 6072066657502822484839632301002326016, #[(⟨6, 121, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2417, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03885, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16219, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16271, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16403, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16450, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17657, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17672, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17737, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17757, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17979, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18034, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18045, ⟨#[1, 0, 4, 6, 3, 5, 2], #[1, 0, 6, 4, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v18419, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18968, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18999, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19442, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19481, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17985, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18040, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18049, ⟨#[1, 0, 4, 6, 5, 3, 2], #[1, 0, 6, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v18425, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18973, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19004, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19448, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19487, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18984, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19464, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19015, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19503, ⟨#[2, 0, 5, 6, 3, 4, 1], #[1, 6, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19949, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19974, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19977, ⟨#[2, 1, 5, 6, 3, 4, 0], #[6, 1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19995, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows01840
end
