module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskMoves.Rows13824
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P005
public import ENReplay.Keys.P010
public import ENReplay.Keys.P012
public import ENReplay.Keys.P014
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P042
public import ENReplay.Keys.P047
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P057
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P071
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063
public import ENReplay.Keys.P002
public import ENReplay.Keys.P007
public import ENReplay.Keys.P008

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows13952

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11943 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-70831) 67108864, #[(⟨6, 5873, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113640, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375932, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11945, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove263), (EN.Certificate.SharedKeys.v21978, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove264), (EN.Certificate.SharedKeys.v23241, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove217), (EN.Certificate.SharedKeys.v25094, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove248), (EN.Certificate.SharedKeys.v30891, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (EN.Certificate.SharedKeys.v28129, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove265), (EN.Certificate.SharedKeys.v30975, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove221), (EN.Certificate.SharedKeys.v34758, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove250), (EN.Certificate.SharedKeys.v37873, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (EN.Certificate.SharedKeys.v28129, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove266), (EN.Certificate.SharedKeys.v30975, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove225), (EN.Certificate.SharedKeys.v34758, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove252), (EN.Certificate.SharedKeys.v37873, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (EN.Certificate.SharedKeys.v37852, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove267), (EN.Certificate.SharedKeys.v38010, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove229), (EN.Certificate.SharedKeys.v43644, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove254), (EN.Certificate.SharedKeys.v43658, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (EN.Certificate.SharedKeys.v31646, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove268), (EN.Certificate.SharedKeys.v43840, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (EN.Certificate.SharedKeys.v32444, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (EN.Certificate.SharedKeys.v43897, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (EN.Certificate.SharedKeys.v38371, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove269), (EN.Certificate.SharedKeys.v43948, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (EN.Certificate.SharedKeys.v38637, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (EN.Certificate.SharedKeys.v44009, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (EN.Certificate.SharedKeys.v38371, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove270), (EN.Certificate.SharedKeys.v43948, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (EN.Certificate.SharedKeys.v38637, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (EN.Certificate.SharedKeys.v44009, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (EN.Certificate.SharedKeys.v44042, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove271), (EN.Certificate.SharedKeys.v44071, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (EN.Certificate.SharedKeys.v44098, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove262), (EN.Certificate.SharedKeys.v44135, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11943 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (556455) 33554432, #[(⟨6, 5873, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39920, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375909, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48702, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375911, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113974, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375917, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113982, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375919, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375932, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11944, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (EN.Certificate.SharedKeys.v23213, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove272), (EN.Certificate.SharedKeys.v43736, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove231), (EN.Certificate.SharedKeys.v23580, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove255), (EN.Certificate.SharedKeys.v43818, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (EN.Certificate.SharedKeys.v31646, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove268), (EN.Certificate.SharedKeys.v43840, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (EN.Certificate.SharedKeys.v32444, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (EN.Certificate.SharedKeys.v43897, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (EN.Certificate.SharedKeys.v31646, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove273), (EN.Certificate.SharedKeys.v43840, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove235), (EN.Certificate.SharedKeys.v32444, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove257), (EN.Certificate.SharedKeys.v43897, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (EN.Certificate.SharedKeys.v38371, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove269), (EN.Certificate.SharedKeys.v43948, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (EN.Certificate.SharedKeys.v38637, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (EN.Certificate.SharedKeys.v44009, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (EN.Certificate.SharedKeys.v31646, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove274), (EN.Certificate.SharedKeys.v43840, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove239), (EN.Certificate.SharedKeys.v32444, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove259), (EN.Certificate.SharedKeys.v43897, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (EN.Certificate.SharedKeys.v38371, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove270), (EN.Certificate.SharedKeys.v43948, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (EN.Certificate.SharedKeys.v38637, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (EN.Certificate.SharedKeys.v44009, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (EN.Certificate.SharedKeys.v38371, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove275), (EN.Certificate.SharedKeys.v43948, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove243), (EN.Certificate.SharedKeys.v38637, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove261), (EN.Certificate.SharedKeys.v44009, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (EN.Certificate.SharedKeys.v44042, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove271), (EN.Certificate.SharedKeys.v44071, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (EN.Certificate.SharedKeys.v44098, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove262), (EN.Certificate.SharedKeys.v44135, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11948 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (778665) 67108864, #[(⟨6, 5873, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48113, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48116, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113641, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113656, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375911, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375917, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375919, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375933, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11952, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (EN.Certificate.SharedKeys.v21559, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove215), (EN.Certificate.SharedKeys.v23219, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove216), (EN.Certificate.SharedKeys.v23243, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove217), (EN.Certificate.SharedKeys.v30893, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (EN.Certificate.SharedKeys.v23243, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove219), (EN.Certificate.SharedKeys.v30893, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove220), (EN.Certificate.SharedKeys.v30977, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove221), (EN.Certificate.SharedKeys.v37875, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (EN.Certificate.SharedKeys.v23243, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove223), (EN.Certificate.SharedKeys.v30893, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove224), (EN.Certificate.SharedKeys.v30977, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove225), (EN.Certificate.SharedKeys.v37875, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (EN.Certificate.SharedKeys.v30977, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove227), (EN.Certificate.SharedKeys.v37875, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove228), (EN.Certificate.SharedKeys.v38012, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove229), (EN.Certificate.SharedKeys.v43660, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (EN.Certificate.SharedKeys.v43731, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove231), (EN.Certificate.SharedKeys.v43819, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (EN.Certificate.SharedKeys.v43841, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (EN.Certificate.SharedKeys.v43898, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (EN.Certificate.SharedKeys.v43841, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove235), (EN.Certificate.SharedKeys.v43898, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (EN.Certificate.SharedKeys.v43949, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (EN.Certificate.SharedKeys.v44010, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (EN.Certificate.SharedKeys.v43841, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove239), (EN.Certificate.SharedKeys.v43898, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (EN.Certificate.SharedKeys.v43949, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (EN.Certificate.SharedKeys.v44010, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (EN.Certificate.SharedKeys.v43949, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove243), (EN.Certificate.SharedKeys.v44010, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (EN.Certificate.SharedKeys.v44072, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (EN.Certificate.SharedKeys.v44136, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11948 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-584533) 33554432, #[(⟨6, 5873, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48113, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 58999, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113641, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375777, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375911, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113982, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375919, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375934, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11951, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (EN.Certificate.SharedKeys.v21670, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove247), (EN.Certificate.SharedKeys.v23219, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove216), (EN.Certificate.SharedKeys.v25099, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove248), (EN.Certificate.SharedKeys.v30893, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (EN.Certificate.SharedKeys.v25099, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove249), (EN.Certificate.SharedKeys.v30893, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove220), (EN.Certificate.SharedKeys.v34762, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove250), (EN.Certificate.SharedKeys.v37875, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (EN.Certificate.SharedKeys.v25099, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove251), (EN.Certificate.SharedKeys.v30893, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove224), (EN.Certificate.SharedKeys.v34762, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove252), (EN.Certificate.SharedKeys.v37875, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (EN.Certificate.SharedKeys.v34762, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove253), (EN.Certificate.SharedKeys.v37875, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove228), (EN.Certificate.SharedKeys.v43645, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove254), (EN.Certificate.SharedKeys.v43660, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (EN.Certificate.SharedKeys.v23582, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove255), (EN.Certificate.SharedKeys.v43819, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (EN.Certificate.SharedKeys.v32446, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (EN.Certificate.SharedKeys.v43898, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (EN.Certificate.SharedKeys.v32446, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove257), (EN.Certificate.SharedKeys.v43898, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (EN.Certificate.SharedKeys.v38639, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (EN.Certificate.SharedKeys.v44010, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (EN.Certificate.SharedKeys.v32446, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove259), (EN.Certificate.SharedKeys.v43898, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (EN.Certificate.SharedKeys.v38639, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (EN.Certificate.SharedKeys.v44010, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (EN.Certificate.SharedKeys.v38639, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove261), (EN.Certificate.SharedKeys.v44010, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (EN.Certificate.SharedKeys.v44100, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove262), (EN.Certificate.SharedKeys.v44136, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11948 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (99991) 33554432, #[(⟨6, 5873, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113640, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375932, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11950, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove263), (EN.Certificate.SharedKeys.v21979, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove264), (EN.Certificate.SharedKeys.v23243, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove217), (EN.Certificate.SharedKeys.v25099, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove248), (EN.Certificate.SharedKeys.v30893, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (EN.Certificate.SharedKeys.v28130, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove265), (EN.Certificate.SharedKeys.v30977, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove221), (EN.Certificate.SharedKeys.v34762, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove250), (EN.Certificate.SharedKeys.v37875, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (EN.Certificate.SharedKeys.v28130, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove266), (EN.Certificate.SharedKeys.v30977, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove225), (EN.Certificate.SharedKeys.v34762, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove252), (EN.Certificate.SharedKeys.v37875, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (EN.Certificate.SharedKeys.v37853, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove267), (EN.Certificate.SharedKeys.v38012, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove229), (EN.Certificate.SharedKeys.v43645, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove254), (EN.Certificate.SharedKeys.v43660, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (EN.Certificate.SharedKeys.v31633, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove276), (EN.Certificate.SharedKeys.v43841, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (EN.Certificate.SharedKeys.v32446, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (EN.Certificate.SharedKeys.v43898, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (EN.Certificate.SharedKeys.v38373, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove269), (EN.Certificate.SharedKeys.v43949, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (EN.Certificate.SharedKeys.v38639, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (EN.Certificate.SharedKeys.v44010, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (EN.Certificate.SharedKeys.v38373, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove270), (EN.Certificate.SharedKeys.v43949, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (EN.Certificate.SharedKeys.v38639, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (EN.Certificate.SharedKeys.v44010, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (EN.Certificate.SharedKeys.v44044, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove271), (EN.Certificate.SharedKeys.v44072, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (EN.Certificate.SharedKeys.v44100, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove262), (EN.Certificate.SharedKeys.v44136, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (99991) 33554432, #[(⟨6, 5873, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113640, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375932, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def row6 : WeightedRow := ⟨mkRat (99991) 33554432, #[(⟨6, 5873, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113640, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375932, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11948 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (290607) 8388608, #[(⟨6, 5873, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39920, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375909, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48702, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375911, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113974, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375917, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113982, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375919, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375932, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11949, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (EN.Certificate.SharedKeys.v23202, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove272), (EN.Certificate.SharedKeys.v43731, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove231), (EN.Certificate.SharedKeys.v23582, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove255), (EN.Certificate.SharedKeys.v43819, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (EN.Certificate.SharedKeys.v31633, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove276), (EN.Certificate.SharedKeys.v43841, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (EN.Certificate.SharedKeys.v32446, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (EN.Certificate.SharedKeys.v43898, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (EN.Certificate.SharedKeys.v31633, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove277), (EN.Certificate.SharedKeys.v43841, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove235), (EN.Certificate.SharedKeys.v32446, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove257), (EN.Certificate.SharedKeys.v43898, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (EN.Certificate.SharedKeys.v38373, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove269), (EN.Certificate.SharedKeys.v43949, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (EN.Certificate.SharedKeys.v38639, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (EN.Certificate.SharedKeys.v44010, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (EN.Certificate.SharedKeys.v31633, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove278), (EN.Certificate.SharedKeys.v43841, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove239), (EN.Certificate.SharedKeys.v32446, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove259), (EN.Certificate.SharedKeys.v43898, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (EN.Certificate.SharedKeys.v38373, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove270), (EN.Certificate.SharedKeys.v43949, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (EN.Certificate.SharedKeys.v38639, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (EN.Certificate.SharedKeys.v44010, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (EN.Certificate.SharedKeys.v38373, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove275), (EN.Certificate.SharedKeys.v43949, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove243), (EN.Certificate.SharedKeys.v38639, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove261), (EN.Certificate.SharedKeys.v44010, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (EN.Certificate.SharedKeys.v44044, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove271), (EN.Certificate.SharedKeys.v44072, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (EN.Certificate.SharedKeys.v44100, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove262), (EN.Certificate.SharedKeys.v44136, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02309 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-286881) 16777216, #[(⟨5, 191, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5873, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5951, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6014, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6015, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6014, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02310, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove184), (EN.Certificate.SharedKeys.v11958, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove185), (EN.Certificate.SharedKeys.v12454, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove186), (EN.Certificate.SharedKeys.v13042, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove187), (EN.Certificate.SharedKeys.v13203, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove188), (EN.Certificate.SharedKeys.v13069, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove189), (EN.Certificate.SharedKeys.v13247, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove190), (EN.Certificate.SharedKeys.v13847, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove191), (EN.Certificate.SharedKeys.v14123, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove192), (EN.Certificate.SharedKeys.v13069, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove193), (EN.Certificate.SharedKeys.v13247, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove194), (EN.Certificate.SharedKeys.v13847, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove195), (EN.Certificate.SharedKeys.v14123, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove196), (EN.Certificate.SharedKeys.v13902, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove197), (EN.Certificate.SharedKeys.v14178, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove198), (EN.Certificate.SharedKeys.v14340, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove199), (EN.Certificate.SharedKeys.v14432, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove200)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02309 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-352637) 67108864, #[(⟨5, 191, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 639, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5951, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1791, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6015, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1791, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02320, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove184), (EN.Certificate.SharedKeys.v04654, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove201), (EN.Certificate.SharedKeys.v06831, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove202), (EN.Certificate.SharedKeys.v06876, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove203), (EN.Certificate.SharedKeys.v09377, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove204), (EN.Certificate.SharedKeys.v06876, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove205), (EN.Certificate.SharedKeys.v09377, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove206), (EN.Certificate.SharedKeys.v09414, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove207), (EN.Certificate.SharedKeys.v12246, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove208), (EN.Certificate.SharedKeys.v12454, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove186), (EN.Certificate.SharedKeys.v13203, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove188), (EN.Certificate.SharedKeys.v13247, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove190), (EN.Certificate.SharedKeys.v14123, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove192), (EN.Certificate.SharedKeys.v13247, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove194), (EN.Certificate.SharedKeys.v14123, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove196), (EN.Certificate.SharedKeys.v14178, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove198), (EN.Certificate.SharedKeys.v14432, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove200)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02309 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-570045) 33554432, #[(⟨5, 191, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 759, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6014, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1791, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6015, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5879, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02316, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove184), (EN.Certificate.SharedKeys.v05896, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove210), (EN.Certificate.SharedKeys.v06831, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove202), (EN.Certificate.SharedKeys.v08929, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove211), (EN.Certificate.SharedKeys.v09377, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove204), (EN.Certificate.SharedKeys.v08929, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove212), (EN.Certificate.SharedKeys.v09377, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove206), (EN.Certificate.SharedKeys.v12150, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove213), (EN.Certificate.SharedKeys.v12246, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove208), (EN.Certificate.SharedKeys.v13042, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove187), (EN.Certificate.SharedKeys.v13203, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove188), (EN.Certificate.SharedKeys.v13847, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove191), (EN.Certificate.SharedKeys.v14123, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove192), (EN.Certificate.SharedKeys.v13847, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove195), (EN.Certificate.SharedKeys.v14123, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove196), (EN.Certificate.SharedKeys.v14340, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove199), (EN.Certificate.SharedKeys.v14432, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove200)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02309 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-921197) 67108864, #[(⟨5, 191, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 759, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02312, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove279), (EN.Certificate.SharedKeys.v05919, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove280), (EN.Certificate.SharedKeys.v06876, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove203), (EN.Certificate.SharedKeys.v08929, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove211), (EN.Certificate.SharedKeys.v09377, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove204), (EN.Certificate.SharedKeys.v08977, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove281), (EN.Certificate.SharedKeys.v09414, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove207), (EN.Certificate.SharedKeys.v12150, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove213), (EN.Certificate.SharedKeys.v12246, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove208), (EN.Certificate.SharedKeys.v13069, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove189), (EN.Certificate.SharedKeys.v13247, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove190), (EN.Certificate.SharedKeys.v13847, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove191), (EN.Certificate.SharedKeys.v14123, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove192), (EN.Certificate.SharedKeys.v13902, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove197), (EN.Certificate.SharedKeys.v14178, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove198), (EN.Certificate.SharedKeys.v14340, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove199), (EN.Certificate.SharedKeys.v14432, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove200)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-921197) 67108864, #[(⟨5, 191, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 759, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11953 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (419369) 16777216, #[(⟨6, 5873, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11958, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (EN.Certificate.SharedKeys.v21560, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove215), (EN.Certificate.SharedKeys.v23220, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove216), (EN.Certificate.SharedKeys.v23244, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove217), (EN.Certificate.SharedKeys.v30894, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (EN.Certificate.SharedKeys.v23247, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove219), (EN.Certificate.SharedKeys.v30895, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove220), (EN.Certificate.SharedKeys.v30979, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove221), (EN.Certificate.SharedKeys.v37876, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (EN.Certificate.SharedKeys.v23247, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove223), (EN.Certificate.SharedKeys.v30895, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove224), (EN.Certificate.SharedKeys.v30979, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove225), (EN.Certificate.SharedKeys.v37876, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (EN.Certificate.SharedKeys.v30982, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove227), (EN.Certificate.SharedKeys.v37878, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove228), (EN.Certificate.SharedKeys.v38014, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove229), (EN.Certificate.SharedKeys.v43662, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (EN.Certificate.SharedKeys.v43738, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove231), (EN.Certificate.SharedKeys.v43822, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (EN.Certificate.SharedKeys.v43844, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (EN.Certificate.SharedKeys.v43899, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (EN.Certificate.SharedKeys.v43846, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove235), (EN.Certificate.SharedKeys.v43900, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (EN.Certificate.SharedKeys.v43950, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (EN.Certificate.SharedKeys.v44011, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (EN.Certificate.SharedKeys.v43846, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove239), (EN.Certificate.SharedKeys.v43900, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (EN.Certificate.SharedKeys.v43950, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (EN.Certificate.SharedKeys.v44011, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (EN.Certificate.SharedKeys.v43951, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove243), (EN.Certificate.SharedKeys.v44012, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (EN.Certificate.SharedKeys.v44073, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (EN.Certificate.SharedKeys.v44137, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11953 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-938313) 33554432, #[(⟨6, 5873, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11957, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (EN.Certificate.SharedKeys.v21668, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove247), (EN.Certificate.SharedKeys.v23220, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove216), (EN.Certificate.SharedKeys.v25087, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove248), (EN.Certificate.SharedKeys.v30894, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (EN.Certificate.SharedKeys.v25095, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove249), (EN.Certificate.SharedKeys.v30895, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove220), (EN.Certificate.SharedKeys.v34752, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove250), (EN.Certificate.SharedKeys.v37876, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (EN.Certificate.SharedKeys.v25095, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove251), (EN.Certificate.SharedKeys.v30895, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove224), (EN.Certificate.SharedKeys.v34752, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove252), (EN.Certificate.SharedKeys.v37876, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (EN.Certificate.SharedKeys.v34759, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove253), (EN.Certificate.SharedKeys.v37878, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove228), (EN.Certificate.SharedKeys.v43646, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove254), (EN.Certificate.SharedKeys.v43662, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (EN.Certificate.SharedKeys.v23576, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove255), (EN.Certificate.SharedKeys.v43822, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (EN.Certificate.SharedKeys.v32421, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (EN.Certificate.SharedKeys.v43899, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (EN.Certificate.SharedKeys.v32430, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove257), (EN.Certificate.SharedKeys.v43900, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (EN.Certificate.SharedKeys.v38614, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (EN.Certificate.SharedKeys.v44011, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (EN.Certificate.SharedKeys.v32430, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove259), (EN.Certificate.SharedKeys.v43900, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (EN.Certificate.SharedKeys.v38614, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (EN.Certificate.SharedKeys.v44011, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (EN.Certificate.SharedKeys.v38631, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove261), (EN.Certificate.SharedKeys.v44012, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (EN.Certificate.SharedKeys.v44091, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove262), (EN.Certificate.SharedKeys.v44137, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11953 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-218917) 67108864, #[(⟨6, 5873, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39534, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113640, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375932, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11956, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (EN.Certificate.SharedKeys.v21961, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove264), (EN.Certificate.SharedKeys.v23244, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove217), (EN.Certificate.SharedKeys.v25087, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove248), (EN.Certificate.SharedKeys.v30894, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (EN.Certificate.SharedKeys.v28114, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove265), (EN.Certificate.SharedKeys.v30979, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove221), (EN.Certificate.SharedKeys.v34752, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove250), (EN.Certificate.SharedKeys.v37876, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (EN.Certificate.SharedKeys.v28114, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove266), (EN.Certificate.SharedKeys.v30979, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove225), (EN.Certificate.SharedKeys.v34752, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove252), (EN.Certificate.SharedKeys.v37876, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (EN.Certificate.SharedKeys.v37855, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove267), (EN.Certificate.SharedKeys.v38014, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove229), (EN.Certificate.SharedKeys.v43646, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove254), (EN.Certificate.SharedKeys.v43662, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (EN.Certificate.SharedKeys.v31637, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove268), (EN.Certificate.SharedKeys.v43844, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (EN.Certificate.SharedKeys.v32421, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (EN.Certificate.SharedKeys.v43899, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (EN.Certificate.SharedKeys.v38356, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove269), (EN.Certificate.SharedKeys.v43950, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (EN.Certificate.SharedKeys.v38614, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (EN.Certificate.SharedKeys.v44011, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (EN.Certificate.SharedKeys.v38356, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove270), (EN.Certificate.SharedKeys.v43950, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (EN.Certificate.SharedKeys.v38614, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (EN.Certificate.SharedKeys.v44011, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (EN.Certificate.SharedKeys.v44035, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove271), (EN.Certificate.SharedKeys.v44073, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (EN.Certificate.SharedKeys.v44091, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove262), (EN.Certificate.SharedKeys.v44137, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayDegreeRows.Rows13952
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13968

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11953 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (82943) 8388608, #[(⟨6, 5873, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11955, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove282), (EN.Certificate.SharedKeys.v21980, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove283), (EN.Certificate.SharedKeys.v23247, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove219), (EN.Certificate.SharedKeys.v25095, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove249), (EN.Certificate.SharedKeys.v30895, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove220), (EN.Certificate.SharedKeys.v28114, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove265), (EN.Certificate.SharedKeys.v30979, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove221), (EN.Certificate.SharedKeys.v34752, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove250), (EN.Certificate.SharedKeys.v37876, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (EN.Certificate.SharedKeys.v28131, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove284), (EN.Certificate.SharedKeys.v30982, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove227), (EN.Certificate.SharedKeys.v34759, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove253), (EN.Certificate.SharedKeys.v37878, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove228), (EN.Certificate.SharedKeys.v37855, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove267), (EN.Certificate.SharedKeys.v38014, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove229), (EN.Certificate.SharedKeys.v43646, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove254), (EN.Certificate.SharedKeys.v43662, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (EN.Certificate.SharedKeys.v31641, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove273), (EN.Certificate.SharedKeys.v43846, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove235), (EN.Certificate.SharedKeys.v32430, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove257), (EN.Certificate.SharedKeys.v43900, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (EN.Certificate.SharedKeys.v38356, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove269), (EN.Certificate.SharedKeys.v43950, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (EN.Certificate.SharedKeys.v38614, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (EN.Certificate.SharedKeys.v44011, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (EN.Certificate.SharedKeys.v38365, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove275), (EN.Certificate.SharedKeys.v43951, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove243), (EN.Certificate.SharedKeys.v38631, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove261), (EN.Certificate.SharedKeys.v44012, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (EN.Certificate.SharedKeys.v44035, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove271), (EN.Certificate.SharedKeys.v44073, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (EN.Certificate.SharedKeys.v44091, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove262), (EN.Certificate.SharedKeys.v44137, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (82943) 8388608, #[(⟨6, 5873, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11953 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-4007027) 67108864, #[(⟨6, 5873, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39920, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375909, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48702, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113974, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113974, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11954, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (EN.Certificate.SharedKeys.v23210, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove272), (EN.Certificate.SharedKeys.v43738, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove231), (EN.Certificate.SharedKeys.v23576, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove255), (EN.Certificate.SharedKeys.v43822, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (EN.Certificate.SharedKeys.v31637, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove268), (EN.Certificate.SharedKeys.v43844, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (EN.Certificate.SharedKeys.v32421, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (EN.Certificate.SharedKeys.v43899, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (EN.Certificate.SharedKeys.v31641, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove273), (EN.Certificate.SharedKeys.v43846, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove235), (EN.Certificate.SharedKeys.v32430, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove257), (EN.Certificate.SharedKeys.v43900, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (EN.Certificate.SharedKeys.v38356, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove269), (EN.Certificate.SharedKeys.v43950, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (EN.Certificate.SharedKeys.v38614, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (EN.Certificate.SharedKeys.v44011, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (EN.Certificate.SharedKeys.v31641, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove274), (EN.Certificate.SharedKeys.v43846, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove239), (EN.Certificate.SharedKeys.v32430, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove259), (EN.Certificate.SharedKeys.v43900, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (EN.Certificate.SharedKeys.v38356, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove270), (EN.Certificate.SharedKeys.v43950, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (EN.Certificate.SharedKeys.v38614, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (EN.Certificate.SharedKeys.v44011, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (EN.Certificate.SharedKeys.v38365, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove275), (EN.Certificate.SharedKeys.v43951, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove243), (EN.Certificate.SharedKeys.v38631, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove261), (EN.Certificate.SharedKeys.v44012, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (EN.Certificate.SharedKeys.v44035, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove271), (EN.Certificate.SharedKeys.v44073, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (EN.Certificate.SharedKeys.v44091, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove262), (EN.Certificate.SharedKeys.v44137, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02373 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1787959) 33554432, #[(⟨5, 191, 3, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 3, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5873, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6014, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6015, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6142, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02374, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove184), (EN.Certificate.SharedKeys.v11964, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove185), (EN.Certificate.SharedKeys.v12469, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove186), (EN.Certificate.SharedKeys.v13080, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove285), (EN.Certificate.SharedKeys.v13307, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove188), (EN.Certificate.SharedKeys.v13080, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove286), (EN.Certificate.SharedKeys.v13307, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove190), (EN.Certificate.SharedKeys.v13953, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove191), (EN.Certificate.SharedKeys.v14229, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove192), (EN.Certificate.SharedKeys.v13122, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove193), (EN.Certificate.SharedKeys.v13314, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove194), (EN.Certificate.SharedKeys.v13959, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove195), (EN.Certificate.SharedKeys.v14235, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove196), (EN.Certificate.SharedKeys.v13959, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove197), (EN.Certificate.SharedKeys.v14235, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove198), (EN.Certificate.SharedKeys.v14384, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove199), (EN.Certificate.SharedKeys.v14476, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove200)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02373 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1366395) 67108864, #[(⟨5, 191, 3, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 3, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 639, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5951, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1791, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6015, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5887, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02384, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove184), (EN.Certificate.SharedKeys.v04680, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove201), (EN.Certificate.SharedKeys.v06948, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove202), (EN.Certificate.SharedKeys.v06948, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove203), (EN.Certificate.SharedKeys.v09445, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove204), (EN.Certificate.SharedKeys.v06961, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove205), (EN.Certificate.SharedKeys.v09450, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove206), (EN.Certificate.SharedKeys.v09450, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove207), (EN.Certificate.SharedKeys.v12267, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove208), (EN.Certificate.SharedKeys.v12469, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove186), (EN.Certificate.SharedKeys.v13307, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove188), (EN.Certificate.SharedKeys.v13307, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove190), (EN.Certificate.SharedKeys.v14229, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove192), (EN.Certificate.SharedKeys.v13314, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove194), (EN.Certificate.SharedKeys.v14235, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove196), (EN.Certificate.SharedKeys.v14235, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove198), (EN.Certificate.SharedKeys.v14476, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove200)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02373 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-28855) 8388608, #[(⟨5, 191, 3, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 3, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 759, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02379, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove287), (EN.Certificate.SharedKeys.v05936, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove288), (EN.Certificate.SharedKeys.v06948, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove202), (EN.Certificate.SharedKeys.v09009, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove211), (EN.Certificate.SharedKeys.v09445, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove204), (EN.Certificate.SharedKeys.v09015, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove212), (EN.Certificate.SharedKeys.v09450, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove206), (EN.Certificate.SharedKeys.v12187, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove213), (EN.Certificate.SharedKeys.v12267, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove208), (EN.Certificate.SharedKeys.v13080, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove285), (EN.Certificate.SharedKeys.v13307, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove188), (EN.Certificate.SharedKeys.v13953, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove191), (EN.Certificate.SharedKeys.v14229, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove192), (EN.Certificate.SharedKeys.v13959, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove195), (EN.Certificate.SharedKeys.v14235, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove196), (EN.Certificate.SharedKeys.v14384, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove199), (EN.Certificate.SharedKeys.v14476, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove200)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-28855) 8388608, #[(⟨5, 191, 3, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 3, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 759, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02373 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1212135) 67108864, #[(⟨5, 191, 3, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 3, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 759, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6014, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1791, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6015, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5879, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02376, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove184), (EN.Certificate.SharedKeys.v05959, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove289), (EN.Certificate.SharedKeys.v06961, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove205), (EN.Certificate.SharedKeys.v09015, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove212), (EN.Certificate.SharedKeys.v09450, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove206), (EN.Certificate.SharedKeys.v09015, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove281), (EN.Certificate.SharedKeys.v09450, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove207), (EN.Certificate.SharedKeys.v12187, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove213), (EN.Certificate.SharedKeys.v12267, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove208), (EN.Certificate.SharedKeys.v13122, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove193), (EN.Certificate.SharedKeys.v13314, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove194), (EN.Certificate.SharedKeys.v13959, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove195), (EN.Certificate.SharedKeys.v14235, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove196), (EN.Certificate.SharedKeys.v13959, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove197), (EN.Certificate.SharedKeys.v14235, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove198), (EN.Certificate.SharedKeys.v14384, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove199), (EN.Certificate.SharedKeys.v14476, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove200)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11959 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (197041) 16777216, #[(⟨6, 5873, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113656, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375933, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11964, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (EN.Certificate.SharedKeys.v21561, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove215), (EN.Certificate.SharedKeys.v23222, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove216), (EN.Certificate.SharedKeys.v23245, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove217), (EN.Certificate.SharedKeys.v30897, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (EN.Certificate.SharedKeys.v23245, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove219), (EN.Certificate.SharedKeys.v30897, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove220), (EN.Certificate.SharedKeys.v30978, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove221), (EN.Certificate.SharedKeys.v37879, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (EN.Certificate.SharedKeys.v23248, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove223), (EN.Certificate.SharedKeys.v30899, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove224), (EN.Certificate.SharedKeys.v30980, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove225), (EN.Certificate.SharedKeys.v37881, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (EN.Certificate.SharedKeys.v30980, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove227), (EN.Certificate.SharedKeys.v37881, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove228), (EN.Certificate.SharedKeys.v38013, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove229), (EN.Certificate.SharedKeys.v43664, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (EN.Certificate.SharedKeys.v43739, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove231), (EN.Certificate.SharedKeys.v43823, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (EN.Certificate.SharedKeys.v43845, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (EN.Certificate.SharedKeys.v43901, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (EN.Certificate.SharedKeys.v43845, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove235), (EN.Certificate.SharedKeys.v43901, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (EN.Certificate.SharedKeys.v43952, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (EN.Certificate.SharedKeys.v44013, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (EN.Certificate.SharedKeys.v43847, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove239), (EN.Certificate.SharedKeys.v43902, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (EN.Certificate.SharedKeys.v43953, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (EN.Certificate.SharedKeys.v44014, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (EN.Certificate.SharedKeys.v43953, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove243), (EN.Certificate.SharedKeys.v44014, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (EN.Certificate.SharedKeys.v44074, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (EN.Certificate.SharedKeys.v44138, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11959 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-101719) 8388608, #[(⟨6, 5873, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375777, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375934, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11963, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (EN.Certificate.SharedKeys.v21671, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove247), (EN.Certificate.SharedKeys.v23222, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove216), (EN.Certificate.SharedKeys.v25097, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove248), (EN.Certificate.SharedKeys.v30897, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (EN.Certificate.SharedKeys.v25097, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove249), (EN.Certificate.SharedKeys.v30897, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove220), (EN.Certificate.SharedKeys.v34760, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove250), (EN.Certificate.SharedKeys.v37879, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (EN.Certificate.SharedKeys.v25100, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove251), (EN.Certificate.SharedKeys.v30899, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove224), (EN.Certificate.SharedKeys.v34761, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove252), (EN.Certificate.SharedKeys.v37881, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (EN.Certificate.SharedKeys.v34761, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove253), (EN.Certificate.SharedKeys.v37881, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove228), (EN.Certificate.SharedKeys.v43647, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove254), (EN.Certificate.SharedKeys.v43664, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (EN.Certificate.SharedKeys.v23584, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove255), (EN.Certificate.SharedKeys.v43823, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (EN.Certificate.SharedKeys.v32447, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (EN.Certificate.SharedKeys.v43901, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (EN.Certificate.SharedKeys.v32447, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove257), (EN.Certificate.SharedKeys.v43901, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (EN.Certificate.SharedKeys.v38640, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (EN.Certificate.SharedKeys.v44013, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (EN.Certificate.SharedKeys.v32449, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove259), (EN.Certificate.SharedKeys.v43902, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (EN.Certificate.SharedKeys.v38642, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (EN.Certificate.SharedKeys.v44014, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (EN.Certificate.SharedKeys.v38642, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove261), (EN.Certificate.SharedKeys.v44014, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (EN.Certificate.SharedKeys.v44101, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove262), (EN.Certificate.SharedKeys.v44138, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11959 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (3449) 2097152, #[(⟨6, 5873, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39534, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11962, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove290), (EN.Certificate.SharedKeys.v21968, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove264), (EN.Certificate.SharedKeys.v23245, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove217), (EN.Certificate.SharedKeys.v25097, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove248), (EN.Certificate.SharedKeys.v30897, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (EN.Certificate.SharedKeys.v28105, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove265), (EN.Certificate.SharedKeys.v30978, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove221), (EN.Certificate.SharedKeys.v34760, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove250), (EN.Certificate.SharedKeys.v37879, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (EN.Certificate.SharedKeys.v28121, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove266), (EN.Certificate.SharedKeys.v30980, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove225), (EN.Certificate.SharedKeys.v34761, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove252), (EN.Certificate.SharedKeys.v37881, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (EN.Certificate.SharedKeys.v37854, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove267), (EN.Certificate.SharedKeys.v38013, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove229), (EN.Certificate.SharedKeys.v43647, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove254), (EN.Certificate.SharedKeys.v43664, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (EN.Certificate.SharedKeys.v31644, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove276), (EN.Certificate.SharedKeys.v43845, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (EN.Certificate.SharedKeys.v32447, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (EN.Certificate.SharedKeys.v43901, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (EN.Certificate.SharedKeys.v38374, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove269), (EN.Certificate.SharedKeys.v43952, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (EN.Certificate.SharedKeys.v38640, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (EN.Certificate.SharedKeys.v44013, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (EN.Certificate.SharedKeys.v38376, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove270), (EN.Certificate.SharedKeys.v43953, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (EN.Certificate.SharedKeys.v38642, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (EN.Certificate.SharedKeys.v44014, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (EN.Certificate.SharedKeys.v44045, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove271), (EN.Certificate.SharedKeys.v44074, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (EN.Certificate.SharedKeys.v44101, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove262), (EN.Certificate.SharedKeys.v44138, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (3449) 2097152, #[(⟨6, 5873, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39534, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11959 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-122555) 16777216, #[(⟨6, 5873, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113640, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375932, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11961, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (EN.Certificate.SharedKeys.v21981, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove291), (EN.Certificate.SharedKeys.v23248, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove223), (EN.Certificate.SharedKeys.v25100, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove251), (EN.Certificate.SharedKeys.v30899, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove224), (EN.Certificate.SharedKeys.v28121, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove266), (EN.Certificate.SharedKeys.v30980, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove225), (EN.Certificate.SharedKeys.v34761, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove252), (EN.Certificate.SharedKeys.v37881, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (EN.Certificate.SharedKeys.v28121, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove284), (EN.Certificate.SharedKeys.v30980, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove227), (EN.Certificate.SharedKeys.v34761, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove253), (EN.Certificate.SharedKeys.v37881, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove228), (EN.Certificate.SharedKeys.v37854, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove267), (EN.Certificate.SharedKeys.v38013, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove229), (EN.Certificate.SharedKeys.v43647, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove254), (EN.Certificate.SharedKeys.v43664, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (EN.Certificate.SharedKeys.v31648, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove274), (EN.Certificate.SharedKeys.v43847, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove239), (EN.Certificate.SharedKeys.v32449, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove259), (EN.Certificate.SharedKeys.v43902, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (EN.Certificate.SharedKeys.v38376, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove270), (EN.Certificate.SharedKeys.v43953, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (EN.Certificate.SharedKeys.v38642, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (EN.Certificate.SharedKeys.v44014, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (EN.Certificate.SharedKeys.v38376, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove275), (EN.Certificate.SharedKeys.v43953, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove243), (EN.Certificate.SharedKeys.v38642, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove261), (EN.Certificate.SharedKeys.v44014, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (EN.Certificate.SharedKeys.v44045, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove271), (EN.Certificate.SharedKeys.v44074, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (EN.Certificate.SharedKeys.v44101, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove262), (EN.Certificate.SharedKeys.v44138, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11959 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (71945) 67108864, #[(⟨6, 5873, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39920, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375909, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48702, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113974, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375932, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11960, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (EN.Certificate.SharedKeys.v23214, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove272), (EN.Certificate.SharedKeys.v43739, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove231), (EN.Certificate.SharedKeys.v23584, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove255), (EN.Certificate.SharedKeys.v43823, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (EN.Certificate.SharedKeys.v31644, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove276), (EN.Certificate.SharedKeys.v43845, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (EN.Certificate.SharedKeys.v32447, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (EN.Certificate.SharedKeys.v43901, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (EN.Certificate.SharedKeys.v31644, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove277), (EN.Certificate.SharedKeys.v43845, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove235), (EN.Certificate.SharedKeys.v32447, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove257), (EN.Certificate.SharedKeys.v43901, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (EN.Certificate.SharedKeys.v38374, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove269), (EN.Certificate.SharedKeys.v43952, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (EN.Certificate.SharedKeys.v38640, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (EN.Certificate.SharedKeys.v44013, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (EN.Certificate.SharedKeys.v31648, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove274), (EN.Certificate.SharedKeys.v43847, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove239), (EN.Certificate.SharedKeys.v32449, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove259), (EN.Certificate.SharedKeys.v43902, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (EN.Certificate.SharedKeys.v38376, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove270), (EN.Certificate.SharedKeys.v43953, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (EN.Certificate.SharedKeys.v38642, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (EN.Certificate.SharedKeys.v44014, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (EN.Certificate.SharedKeys.v38376, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove275), (EN.Certificate.SharedKeys.v43953, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove243), (EN.Certificate.SharedKeys.v38642, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove261), (EN.Certificate.SharedKeys.v44014, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (EN.Certificate.SharedKeys.v44045, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove271), (EN.Certificate.SharedKeys.v44074, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (EN.Certificate.SharedKeys.v44101, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove262), (EN.Certificate.SharedKeys.v44138, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11965 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3092697) 67108864, #[(⟨6, 5873, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48113, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48116, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113641, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113656, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375911, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375917, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375919, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375933, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11969, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (EN.Certificate.SharedKeys.v21562, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove215), (EN.Certificate.SharedKeys.v23228, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove216), (EN.Certificate.SharedKeys.v23256, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove217), (EN.Certificate.SharedKeys.v30908, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (EN.Certificate.SharedKeys.v23256, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove219), (EN.Certificate.SharedKeys.v30908, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove220), (EN.Certificate.SharedKeys.v30990, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove221), (EN.Certificate.SharedKeys.v37890, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (EN.Certificate.SharedKeys.v23256, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove223), (EN.Certificate.SharedKeys.v30908, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove224), (EN.Certificate.SharedKeys.v30990, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove225), (EN.Certificate.SharedKeys.v37890, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (EN.Certificate.SharedKeys.v30990, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove227), (EN.Certificate.SharedKeys.v37890, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove228), (EN.Certificate.SharedKeys.v38016, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove229), (EN.Certificate.SharedKeys.v43665, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (EN.Certificate.SharedKeys.v43730, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove231), (EN.Certificate.SharedKeys.v43824, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (EN.Certificate.SharedKeys.v43848, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (EN.Certificate.SharedKeys.v43903, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (EN.Certificate.SharedKeys.v43848, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove235), (EN.Certificate.SharedKeys.v43903, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (EN.Certificate.SharedKeys.v43954, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (EN.Certificate.SharedKeys.v44015, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (EN.Certificate.SharedKeys.v43848, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove239), (EN.Certificate.SharedKeys.v43903, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (EN.Certificate.SharedKeys.v43954, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (EN.Certificate.SharedKeys.v44015, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (EN.Certificate.SharedKeys.v43954, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove243), (EN.Certificate.SharedKeys.v44015, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (EN.Certificate.SharedKeys.v44075, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (EN.Certificate.SharedKeys.v44139, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11965 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-422017) 8388608, #[(⟨6, 5873, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48113, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 58999, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113641, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375777, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375911, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375919, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375934, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11968, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (EN.Certificate.SharedKeys.v21681, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove247), (EN.Certificate.SharedKeys.v23228, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove216), (EN.Certificate.SharedKeys.v25122, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove248), (EN.Certificate.SharedKeys.v30908, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (EN.Certificate.SharedKeys.v25122, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove249), (EN.Certificate.SharedKeys.v30908, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove220), (EN.Certificate.SharedKeys.v34777, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove250), (EN.Certificate.SharedKeys.v37890, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (EN.Certificate.SharedKeys.v25122, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove251), (EN.Certificate.SharedKeys.v30908, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove224), (EN.Certificate.SharedKeys.v34777, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove252), (EN.Certificate.SharedKeys.v37890, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (EN.Certificate.SharedKeys.v34777, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove253), (EN.Certificate.SharedKeys.v37890, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove228), (EN.Certificate.SharedKeys.v43648, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove254), (EN.Certificate.SharedKeys.v43665, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (EN.Certificate.SharedKeys.v23585, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove255), (EN.Certificate.SharedKeys.v43824, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (EN.Certificate.SharedKeys.v32455, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (EN.Certificate.SharedKeys.v43903, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (EN.Certificate.SharedKeys.v32455, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove257), (EN.Certificate.SharedKeys.v43903, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (EN.Certificate.SharedKeys.v38648, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (EN.Certificate.SharedKeys.v44015, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (EN.Certificate.SharedKeys.v32455, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove259), (EN.Certificate.SharedKeys.v43903, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (EN.Certificate.SharedKeys.v38648, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (EN.Certificate.SharedKeys.v44015, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (EN.Certificate.SharedKeys.v38648, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove261), (EN.Certificate.SharedKeys.v44015, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (EN.Certificate.SharedKeys.v44102, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove292), (EN.Certificate.SharedKeys.v44139, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayDegreeRows.Rows13968
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13984

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11965 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (460685) 67108864, #[(⟨6, 5873, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113640, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375932, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11967, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove263), (EN.Certificate.SharedKeys.v21982, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove264), (EN.Certificate.SharedKeys.v23256, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove217), (EN.Certificate.SharedKeys.v25122, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove248), (EN.Certificate.SharedKeys.v30908, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (EN.Certificate.SharedKeys.v28132, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove265), (EN.Certificate.SharedKeys.v30990, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove221), (EN.Certificate.SharedKeys.v34777, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove250), (EN.Certificate.SharedKeys.v37890, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (EN.Certificate.SharedKeys.v28132, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove266), (EN.Certificate.SharedKeys.v30990, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove225), (EN.Certificate.SharedKeys.v34777, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove252), (EN.Certificate.SharedKeys.v37890, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (EN.Certificate.SharedKeys.v37857, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove267), (EN.Certificate.SharedKeys.v38016, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove229), (EN.Certificate.SharedKeys.v43648, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove254), (EN.Certificate.SharedKeys.v43665, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (EN.Certificate.SharedKeys.v31627, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove276), (EN.Certificate.SharedKeys.v43848, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (EN.Certificate.SharedKeys.v32455, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (EN.Certificate.SharedKeys.v43903, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (EN.Certificate.SharedKeys.v38382, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove269), (EN.Certificate.SharedKeys.v43954, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (EN.Certificate.SharedKeys.v38648, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (EN.Certificate.SharedKeys.v44015, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (EN.Certificate.SharedKeys.v38382, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove270), (EN.Certificate.SharedKeys.v43954, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (EN.Certificate.SharedKeys.v38648, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (EN.Certificate.SharedKeys.v44015, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (EN.Certificate.SharedKeys.v44046, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove293), (EN.Certificate.SharedKeys.v44075, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (EN.Certificate.SharedKeys.v44102, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove292), (EN.Certificate.SharedKeys.v44139, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (460685) 67108864, #[(⟨6, 5873, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113640, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375932, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def row2 : WeightedRow := ⟨mkRat (460685) 67108864, #[(⟨6, 5873, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113640, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375932, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11965 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1004237) 67108864, #[(⟨6, 5873, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39920, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375909, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48702, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375911, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113974, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375917, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375919, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375932, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11966, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (EN.Certificate.SharedKeys.v23199, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove272), (EN.Certificate.SharedKeys.v43730, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove231), (EN.Certificate.SharedKeys.v23585, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove255), (EN.Certificate.SharedKeys.v43824, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (EN.Certificate.SharedKeys.v31627, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove276), (EN.Certificate.SharedKeys.v43848, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (EN.Certificate.SharedKeys.v32455, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (EN.Certificate.SharedKeys.v43903, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (EN.Certificate.SharedKeys.v31627, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove277), (EN.Certificate.SharedKeys.v43848, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove235), (EN.Certificate.SharedKeys.v32455, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove257), (EN.Certificate.SharedKeys.v43903, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (EN.Certificate.SharedKeys.v38382, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove269), (EN.Certificate.SharedKeys.v43954, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (EN.Certificate.SharedKeys.v38648, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (EN.Certificate.SharedKeys.v44015, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (EN.Certificate.SharedKeys.v31627, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove278), (EN.Certificate.SharedKeys.v43848, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove239), (EN.Certificate.SharedKeys.v32455, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove259), (EN.Certificate.SharedKeys.v43903, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (EN.Certificate.SharedKeys.v38382, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove270), (EN.Certificate.SharedKeys.v43954, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (EN.Certificate.SharedKeys.v38648, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (EN.Certificate.SharedKeys.v44015, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (EN.Certificate.SharedKeys.v38382, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove275), (EN.Certificate.SharedKeys.v43954, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove243), (EN.Certificate.SharedKeys.v38648, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove261), (EN.Certificate.SharedKeys.v44015, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (EN.Certificate.SharedKeys.v44046, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove293), (EN.Certificate.SharedKeys.v44075, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (EN.Certificate.SharedKeys.v44102, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove292), (EN.Certificate.SharedKeys.v44139, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11970 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (212909) 33554432, #[(⟨6, 5873, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11975, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (EN.Certificate.SharedKeys.v21564, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove215), (EN.Certificate.SharedKeys.v23229, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove216), (EN.Certificate.SharedKeys.v23257, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove217), (EN.Certificate.SharedKeys.v30909, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (EN.Certificate.SharedKeys.v23260, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove219), (EN.Certificate.SharedKeys.v30910, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove220), (EN.Certificate.SharedKeys.v30992, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove221), (EN.Certificate.SharedKeys.v37891, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (EN.Certificate.SharedKeys.v23260, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove223), (EN.Certificate.SharedKeys.v30910, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove224), (EN.Certificate.SharedKeys.v30992, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove225), (EN.Certificate.SharedKeys.v37891, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (EN.Certificate.SharedKeys.v30995, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove227), (EN.Certificate.SharedKeys.v37893, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove228), (EN.Certificate.SharedKeys.v38018, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove229), (EN.Certificate.SharedKeys.v43667, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (EN.Certificate.SharedKeys.v43734, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove231), (EN.Certificate.SharedKeys.v43826, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (EN.Certificate.SharedKeys.v43850, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (EN.Certificate.SharedKeys.v43904, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (EN.Certificate.SharedKeys.v43852, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove235), (EN.Certificate.SharedKeys.v43905, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (EN.Certificate.SharedKeys.v43955, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (EN.Certificate.SharedKeys.v44016, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (EN.Certificate.SharedKeys.v43852, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove239), (EN.Certificate.SharedKeys.v43905, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (EN.Certificate.SharedKeys.v43955, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (EN.Certificate.SharedKeys.v44016, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (EN.Certificate.SharedKeys.v43956, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove243), (EN.Certificate.SharedKeys.v44017, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (EN.Certificate.SharedKeys.v44076, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (EN.Certificate.SharedKeys.v44140, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11970 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (6845) 2097152, #[(⟨6, 5873, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11974, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (EN.Certificate.SharedKeys.v21675, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove247), (EN.Certificate.SharedKeys.v23229, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove216), (EN.Certificate.SharedKeys.v25092, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove248), (EN.Certificate.SharedKeys.v30909, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (EN.Certificate.SharedKeys.v25107, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove249), (EN.Certificate.SharedKeys.v30910, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove220), (EN.Certificate.SharedKeys.v34757, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove250), (EN.Certificate.SharedKeys.v37891, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (EN.Certificate.SharedKeys.v25107, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove251), (EN.Certificate.SharedKeys.v30910, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove224), (EN.Certificate.SharedKeys.v34757, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove252), (EN.Certificate.SharedKeys.v37891, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (EN.Certificate.SharedKeys.v34768, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove253), (EN.Certificate.SharedKeys.v37893, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove228), (EN.Certificate.SharedKeys.v43649, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove254), (EN.Certificate.SharedKeys.v43667, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (EN.Certificate.SharedKeys.v23577, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove255), (EN.Certificate.SharedKeys.v43826, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (EN.Certificate.SharedKeys.v32423, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (EN.Certificate.SharedKeys.v43904, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (EN.Certificate.SharedKeys.v32432, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove257), (EN.Certificate.SharedKeys.v43905, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (EN.Certificate.SharedKeys.v38616, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (EN.Certificate.SharedKeys.v44016, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (EN.Certificate.SharedKeys.v32432, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove259), (EN.Certificate.SharedKeys.v43905, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (EN.Certificate.SharedKeys.v38616, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (EN.Certificate.SharedKeys.v44016, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (EN.Certificate.SharedKeys.v38633, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove261), (EN.Certificate.SharedKeys.v44017, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (EN.Certificate.SharedKeys.v44093, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove262), (EN.Certificate.SharedKeys.v44140, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11970 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1731947) 67108864, #[(⟨6, 5873, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39534, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113640, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375932, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11973, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (EN.Certificate.SharedKeys.v21962, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove264), (EN.Certificate.SharedKeys.v23257, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove217), (EN.Certificate.SharedKeys.v25092, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove248), (EN.Certificate.SharedKeys.v30909, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (EN.Certificate.SharedKeys.v28115, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove265), (EN.Certificate.SharedKeys.v30992, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove221), (EN.Certificate.SharedKeys.v34757, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove250), (EN.Certificate.SharedKeys.v37891, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (EN.Certificate.SharedKeys.v28115, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove266), (EN.Certificate.SharedKeys.v30992, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove225), (EN.Certificate.SharedKeys.v34757, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove252), (EN.Certificate.SharedKeys.v37891, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (EN.Certificate.SharedKeys.v37859, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove267), (EN.Certificate.SharedKeys.v38018, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove229), (EN.Certificate.SharedKeys.v43649, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove254), (EN.Certificate.SharedKeys.v43667, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (EN.Certificate.SharedKeys.v31629, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove276), (EN.Certificate.SharedKeys.v43850, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (EN.Certificate.SharedKeys.v32423, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (EN.Certificate.SharedKeys.v43904, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (EN.Certificate.SharedKeys.v38358, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove269), (EN.Certificate.SharedKeys.v43955, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (EN.Certificate.SharedKeys.v38616, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (EN.Certificate.SharedKeys.v44016, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (EN.Certificate.SharedKeys.v38358, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove270), (EN.Certificate.SharedKeys.v43955, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (EN.Certificate.SharedKeys.v38616, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (EN.Certificate.SharedKeys.v44016, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (EN.Certificate.SharedKeys.v44037, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove271), (EN.Certificate.SharedKeys.v44076, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (EN.Certificate.SharedKeys.v44093, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove262), (EN.Certificate.SharedKeys.v44140, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11970 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (271933) 67108864, #[(⟨6, 5873, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11972, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove282), (EN.Certificate.SharedKeys.v21983, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove283), (EN.Certificate.SharedKeys.v23260, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove219), (EN.Certificate.SharedKeys.v25107, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove249), (EN.Certificate.SharedKeys.v30910, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove220), (EN.Certificate.SharedKeys.v28115, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove265), (EN.Certificate.SharedKeys.v30992, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove221), (EN.Certificate.SharedKeys.v34757, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove250), (EN.Certificate.SharedKeys.v37891, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (EN.Certificate.SharedKeys.v28133, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove284), (EN.Certificate.SharedKeys.v30995, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove227), (EN.Certificate.SharedKeys.v34768, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove253), (EN.Certificate.SharedKeys.v37893, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove228), (EN.Certificate.SharedKeys.v37859, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove267), (EN.Certificate.SharedKeys.v38018, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove229), (EN.Certificate.SharedKeys.v43649, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove254), (EN.Certificate.SharedKeys.v43667, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (EN.Certificate.SharedKeys.v31632, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove277), (EN.Certificate.SharedKeys.v43852, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove235), (EN.Certificate.SharedKeys.v32432, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove257), (EN.Certificate.SharedKeys.v43905, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (EN.Certificate.SharedKeys.v38358, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove269), (EN.Certificate.SharedKeys.v43955, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (EN.Certificate.SharedKeys.v38616, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (EN.Certificate.SharedKeys.v44016, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (EN.Certificate.SharedKeys.v38367, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove275), (EN.Certificate.SharedKeys.v43956, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove243), (EN.Certificate.SharedKeys.v38633, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove261), (EN.Certificate.SharedKeys.v44017, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (EN.Certificate.SharedKeys.v44037, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove271), (EN.Certificate.SharedKeys.v44076, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (EN.Certificate.SharedKeys.v44093, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove262), (EN.Certificate.SharedKeys.v44140, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (271933) 67108864, #[(⟨6, 5873, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11970 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3128179) 33554432, #[(⟨6, 5873, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39920, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375909, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48702, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113974, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113974, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11971, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (EN.Certificate.SharedKeys.v23201, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove272), (EN.Certificate.SharedKeys.v43734, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove231), (EN.Certificate.SharedKeys.v23577, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove255), (EN.Certificate.SharedKeys.v43826, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (EN.Certificate.SharedKeys.v31629, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove276), (EN.Certificate.SharedKeys.v43850, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (EN.Certificate.SharedKeys.v32423, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (EN.Certificate.SharedKeys.v43904, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (EN.Certificate.SharedKeys.v31632, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove277), (EN.Certificate.SharedKeys.v43852, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove235), (EN.Certificate.SharedKeys.v32432, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove257), (EN.Certificate.SharedKeys.v43905, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (EN.Certificate.SharedKeys.v38358, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove269), (EN.Certificate.SharedKeys.v43955, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (EN.Certificate.SharedKeys.v38616, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (EN.Certificate.SharedKeys.v44016, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (EN.Certificate.SharedKeys.v31632, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove278), (EN.Certificate.SharedKeys.v43852, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove239), (EN.Certificate.SharedKeys.v32432, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove259), (EN.Certificate.SharedKeys.v43905, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (EN.Certificate.SharedKeys.v38358, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove270), (EN.Certificate.SharedKeys.v43955, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (EN.Certificate.SharedKeys.v38616, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (EN.Certificate.SharedKeys.v44016, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (EN.Certificate.SharedKeys.v38367, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove275), (EN.Certificate.SharedKeys.v43956, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove243), (EN.Certificate.SharedKeys.v38633, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove261), (EN.Certificate.SharedKeys.v44017, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (EN.Certificate.SharedKeys.v44037, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove271), (EN.Certificate.SharedKeys.v44076, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (EN.Certificate.SharedKeys.v44093, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove262), (EN.Certificate.SharedKeys.v44140, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11976 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (2063629) 67108864, #[(⟨6, 5873, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113656, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375933, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11981, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (EN.Certificate.SharedKeys.v21565, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove215), (EN.Certificate.SharedKeys.v23231, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove216), (EN.Certificate.SharedKeys.v23258, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove217), (EN.Certificate.SharedKeys.v30912, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (EN.Certificate.SharedKeys.v23258, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove219), (EN.Certificate.SharedKeys.v30912, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove220), (EN.Certificate.SharedKeys.v30991, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove221), (EN.Certificate.SharedKeys.v37894, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (EN.Certificate.SharedKeys.v23261, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove223), (EN.Certificate.SharedKeys.v30914, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove224), (EN.Certificate.SharedKeys.v30993, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove225), (EN.Certificate.SharedKeys.v37896, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (EN.Certificate.SharedKeys.v30993, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove227), (EN.Certificate.SharedKeys.v37896, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove228), (EN.Certificate.SharedKeys.v38017, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove229), (EN.Certificate.SharedKeys.v43668, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (EN.Certificate.SharedKeys.v43735, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove231), (EN.Certificate.SharedKeys.v43827, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (EN.Certificate.SharedKeys.v43851, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (EN.Certificate.SharedKeys.v43906, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (EN.Certificate.SharedKeys.v43851, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove235), (EN.Certificate.SharedKeys.v43906, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (EN.Certificate.SharedKeys.v43957, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (EN.Certificate.SharedKeys.v44018, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (EN.Certificate.SharedKeys.v43853, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove239), (EN.Certificate.SharedKeys.v43907, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (EN.Certificate.SharedKeys.v43958, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (EN.Certificate.SharedKeys.v44019, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (EN.Certificate.SharedKeys.v43958, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove243), (EN.Certificate.SharedKeys.v44019, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (EN.Certificate.SharedKeys.v44077, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (EN.Certificate.SharedKeys.v44141, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11976 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-39747) 33554432, #[(⟨6, 5873, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375777, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375934, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11980, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (EN.Certificate.SharedKeys.v21682, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove247), (EN.Certificate.SharedKeys.v23231, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove216), (EN.Certificate.SharedKeys.v25117, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove248), (EN.Certificate.SharedKeys.v30912, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (EN.Certificate.SharedKeys.v25117, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove249), (EN.Certificate.SharedKeys.v30912, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove220), (EN.Certificate.SharedKeys.v34771, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove250), (EN.Certificate.SharedKeys.v37894, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (EN.Certificate.SharedKeys.v25123, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove251), (EN.Certificate.SharedKeys.v30914, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove224), (EN.Certificate.SharedKeys.v34776, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove252), (EN.Certificate.SharedKeys.v37896, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (EN.Certificate.SharedKeys.v34776, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove253), (EN.Certificate.SharedKeys.v37896, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove228), (EN.Certificate.SharedKeys.v43650, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove254), (EN.Certificate.SharedKeys.v43668, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (EN.Certificate.SharedKeys.v23587, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove255), (EN.Certificate.SharedKeys.v43827, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (EN.Certificate.SharedKeys.v32456, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (EN.Certificate.SharedKeys.v43906, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (EN.Certificate.SharedKeys.v32456, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove257), (EN.Certificate.SharedKeys.v43906, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (EN.Certificate.SharedKeys.v38649, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (EN.Certificate.SharedKeys.v44018, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (EN.Certificate.SharedKeys.v32458, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove259), (EN.Certificate.SharedKeys.v43907, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (EN.Certificate.SharedKeys.v38651, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (EN.Certificate.SharedKeys.v44019, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (EN.Certificate.SharedKeys.v38651, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove261), (EN.Certificate.SharedKeys.v44019, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (EN.Certificate.SharedKeys.v44103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove292), (EN.Certificate.SharedKeys.v44141, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11976 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-25801) 33554432, #[(⟨6, 5873, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39534, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11979, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove290), (EN.Certificate.SharedKeys.v21969, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove264), (EN.Certificate.SharedKeys.v23258, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove217), (EN.Certificate.SharedKeys.v25117, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove248), (EN.Certificate.SharedKeys.v30912, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (EN.Certificate.SharedKeys.v28106, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove265), (EN.Certificate.SharedKeys.v30991, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove221), (EN.Certificate.SharedKeys.v34771, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove250), (EN.Certificate.SharedKeys.v37894, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (EN.Certificate.SharedKeys.v28122, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove266), (EN.Certificate.SharedKeys.v30993, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove225), (EN.Certificate.SharedKeys.v34776, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove252), (EN.Certificate.SharedKeys.v37896, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (EN.Certificate.SharedKeys.v37858, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove267), (EN.Certificate.SharedKeys.v38017, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove229), (EN.Certificate.SharedKeys.v43650, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove254), (EN.Certificate.SharedKeys.v43668, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (EN.Certificate.SharedKeys.v31630, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove276), (EN.Certificate.SharedKeys.v43851, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (EN.Certificate.SharedKeys.v32456, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (EN.Certificate.SharedKeys.v43906, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (EN.Certificate.SharedKeys.v38383, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove269), (EN.Certificate.SharedKeys.v43957, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (EN.Certificate.SharedKeys.v38649, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (EN.Certificate.SharedKeys.v44018, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (EN.Certificate.SharedKeys.v38385, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove270), (EN.Certificate.SharedKeys.v43958, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (EN.Certificate.SharedKeys.v38651, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (EN.Certificate.SharedKeys.v44019, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (EN.Certificate.SharedKeys.v44047, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove293), (EN.Certificate.SharedKeys.v44077, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (EN.Certificate.SharedKeys.v44103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove292), (EN.Certificate.SharedKeys.v44141, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-25801) 33554432, #[(⟨6, 5873, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39534, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11976 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (31543) 16777216, #[(⟨6, 5873, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113640, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375932, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11978, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (EN.Certificate.SharedKeys.v21984, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove291), (EN.Certificate.SharedKeys.v23261, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove223), (EN.Certificate.SharedKeys.v25123, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove251), (EN.Certificate.SharedKeys.v30914, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove224), (EN.Certificate.SharedKeys.v28122, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove266), (EN.Certificate.SharedKeys.v30993, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove225), (EN.Certificate.SharedKeys.v34776, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove252), (EN.Certificate.SharedKeys.v37896, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (EN.Certificate.SharedKeys.v28122, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove284), (EN.Certificate.SharedKeys.v30993, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove227), (EN.Certificate.SharedKeys.v34776, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove253), (EN.Certificate.SharedKeys.v37896, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove228), (EN.Certificate.SharedKeys.v37858, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove267), (EN.Certificate.SharedKeys.v38017, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove229), (EN.Certificate.SharedKeys.v43650, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove254), (EN.Certificate.SharedKeys.v43668, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (EN.Certificate.SharedKeys.v31634, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove278), (EN.Certificate.SharedKeys.v43853, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove239), (EN.Certificate.SharedKeys.v32458, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove259), (EN.Certificate.SharedKeys.v43907, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (EN.Certificate.SharedKeys.v38385, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove270), (EN.Certificate.SharedKeys.v43958, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (EN.Certificate.SharedKeys.v38651, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (EN.Certificate.SharedKeys.v44019, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (EN.Certificate.SharedKeys.v38385, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove275), (EN.Certificate.SharedKeys.v43958, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove243), (EN.Certificate.SharedKeys.v38651, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove261), (EN.Certificate.SharedKeys.v44019, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (EN.Certificate.SharedKeys.v44047, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove293), (EN.Certificate.SharedKeys.v44077, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (EN.Certificate.SharedKeys.v44103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove292), (EN.Certificate.SharedKeys.v44141, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11976 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (138107) 33554432, #[(⟨6, 5873, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39920, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375909, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48702, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113974, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375932, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11977, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (EN.Certificate.SharedKeys.v23203, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove272), (EN.Certificate.SharedKeys.v43735, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove231), (EN.Certificate.SharedKeys.v23587, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove255), (EN.Certificate.SharedKeys.v43827, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (EN.Certificate.SharedKeys.v31630, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove276), (EN.Certificate.SharedKeys.v43851, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (EN.Certificate.SharedKeys.v32456, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (EN.Certificate.SharedKeys.v43906, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (EN.Certificate.SharedKeys.v31630, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove277), (EN.Certificate.SharedKeys.v43851, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove235), (EN.Certificate.SharedKeys.v32456, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove257), (EN.Certificate.SharedKeys.v43906, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (EN.Certificate.SharedKeys.v38383, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove269), (EN.Certificate.SharedKeys.v43957, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (EN.Certificate.SharedKeys.v38649, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (EN.Certificate.SharedKeys.v44018, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (EN.Certificate.SharedKeys.v31634, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove278), (EN.Certificate.SharedKeys.v43853, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove239), (EN.Certificate.SharedKeys.v32458, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove259), (EN.Certificate.SharedKeys.v43907, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (EN.Certificate.SharedKeys.v38385, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove270), (EN.Certificate.SharedKeys.v43958, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (EN.Certificate.SharedKeys.v38651, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (EN.Certificate.SharedKeys.v44019, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (EN.Certificate.SharedKeys.v38385, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove275), (EN.Certificate.SharedKeys.v43958, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove243), (EN.Certificate.SharedKeys.v38651, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove261), (EN.Certificate.SharedKeys.v44019, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (EN.Certificate.SharedKeys.v44047, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove293), (EN.Certificate.SharedKeys.v44077, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (EN.Certificate.SharedKeys.v44103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove292), (EN.Certificate.SharedKeys.v44141, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 5 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayDegreeRows.Rows13984
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14000

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00683 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-539465) 8388608, #[(⟨4, 63, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 63, 0, 0, #[0, 2, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 0, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 511, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 1023, 0, 0, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00687, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove294), (EN.Certificate.SharedKeys.v02287, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove295), (EN.Certificate.SharedKeys.v03281, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove296), (EN.Certificate.SharedKeys.v03350, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove297), (EN.Certificate.SharedKeys.v03648, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove298), (EN.Certificate.SharedKeys.v03350, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove299), (EN.Certificate.SharedKeys.v03648, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove300), (EN.Certificate.SharedKeys.v03713, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove301), (EN.Certificate.SharedKeys.v03763, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove302)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00683 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1978923) 67108864, #[(⟨4, 63, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 63, 0, 0, #[1, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩, -2), (⟨5, 511, 0, 0, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 511, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 0, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00690, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove294), (EN.Certificate.SharedKeys.v02283, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove184), (EN.Certificate.SharedKeys.v03281, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove296), (EN.Certificate.SharedKeys.v03341, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove303), (EN.Certificate.SharedKeys.v03648, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove298), (EN.Certificate.SharedKeys.v03341, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove304), (EN.Certificate.SharedKeys.v03648, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove300), (EN.Certificate.SharedKeys.v03705, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove305), (EN.Certificate.SharedKeys.v03763, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove302)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00683 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-298517) 16777216, #[(⟨4, 63, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 63, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨5, 191, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 0, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00684, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove306), (EN.Certificate.SharedKeys.v02394, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove307), (EN.Certificate.SharedKeys.v03341, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove303), (EN.Certificate.SharedKeys.v03350, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove297), (EN.Certificate.SharedKeys.v03648, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove298), (EN.Certificate.SharedKeys.v03511, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove308), (EN.Certificate.SharedKeys.v03705, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove305), (EN.Certificate.SharedKeys.v03713, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove301), (EN.Certificate.SharedKeys.v03763, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove302)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-298517) 16777216, #[(⟨4, 63, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 63, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨5, 191, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 0, #[0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02277 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2241757) 67108864, #[(⟨5, 191, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5873, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5951, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6014, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02278, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove184), (EN.Certificate.SharedKeys.v11987, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove185), (EN.Certificate.SharedKeys.v12472, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove309), (EN.Certificate.SharedKeys.v13031, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove187), (EN.Certificate.SharedKeys.v13190, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove188), (EN.Certificate.SharedKeys.v13056, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove189), (EN.Certificate.SharedKeys.v13234, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove190), (EN.Certificate.SharedKeys.v13827, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove191), (EN.Certificate.SharedKeys.v14103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove192), (EN.Certificate.SharedKeys.v13056, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove193), (EN.Certificate.SharedKeys.v13234, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove194), (EN.Certificate.SharedKeys.v13827, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove195), (EN.Certificate.SharedKeys.v14103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove196), (EN.Certificate.SharedKeys.v13896, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove197), (EN.Certificate.SharedKeys.v14172, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove198), (EN.Certificate.SharedKeys.v14328, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove199), (EN.Certificate.SharedKeys.v14420, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove200)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02277 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-883685) 67108864, #[(⟨5, 191, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 639, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5919, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5951, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1791, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1791, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02288, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove184), (EN.Certificate.SharedKeys.v04643, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove310), (EN.Certificate.SharedKeys.v06812, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove202), (EN.Certificate.SharedKeys.v06856, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove203), (EN.Certificate.SharedKeys.v09359, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove204), (EN.Certificate.SharedKeys.v06856, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove205), (EN.Certificate.SharedKeys.v09359, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove206), (EN.Certificate.SharedKeys.v09403, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove207), (EN.Certificate.SharedKeys.v12236, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove208), (EN.Certificate.SharedKeys.v12472, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove309), (EN.Certificate.SharedKeys.v13190, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove188), (EN.Certificate.SharedKeys.v13234, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove190), (EN.Certificate.SharedKeys.v14103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove192), (EN.Certificate.SharedKeys.v13234, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove194), (EN.Certificate.SharedKeys.v14103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove196), (EN.Certificate.SharedKeys.v14172, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove198), (EN.Certificate.SharedKeys.v14420, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove200)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02277 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (26213) 67108864, #[(⟨5, 191, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 759, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1791, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5879, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02284, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove184), (EN.Certificate.SharedKeys.v05885, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove210), (EN.Certificate.SharedKeys.v06812, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove202), (EN.Certificate.SharedKeys.v08909, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove211), (EN.Certificate.SharedKeys.v09359, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove204), (EN.Certificate.SharedKeys.v08909, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove212), (EN.Certificate.SharedKeys.v09359, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove206), (EN.Certificate.SharedKeys.v12138, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove213), (EN.Certificate.SharedKeys.v12236, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove208), (EN.Certificate.SharedKeys.v13031, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove187), (EN.Certificate.SharedKeys.v13190, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove188), (EN.Certificate.SharedKeys.v13827, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove191), (EN.Certificate.SharedKeys.v14103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove192), (EN.Certificate.SharedKeys.v13827, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove195), (EN.Certificate.SharedKeys.v14103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove196), (EN.Certificate.SharedKeys.v14328, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove199), (EN.Certificate.SharedKeys.v14420, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove200)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02277 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (105969) 67108864, #[(⟨5, 191, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 759, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02280, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove279), (EN.Certificate.SharedKeys.v05906, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove280), (EN.Certificate.SharedKeys.v06856, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove203), (EN.Certificate.SharedKeys.v08909, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove211), (EN.Certificate.SharedKeys.v09359, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove204), (EN.Certificate.SharedKeys.v08971, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove281), (EN.Certificate.SharedKeys.v09403, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove207), (EN.Certificate.SharedKeys.v12138, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove213), (EN.Certificate.SharedKeys.v12236, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove208), (EN.Certificate.SharedKeys.v13056, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove189), (EN.Certificate.SharedKeys.v13234, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove190), (EN.Certificate.SharedKeys.v13827, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove191), (EN.Certificate.SharedKeys.v14103, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove192), (EN.Certificate.SharedKeys.v13896, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove197), (EN.Certificate.SharedKeys.v14172, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove198), (EN.Certificate.SharedKeys.v14328, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove199), (EN.Certificate.SharedKeys.v14420, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove200)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (105969) 67108864, #[(⟨5, 191, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 759, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11982 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-4361113) 67108864, #[(⟨6, 5873, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11987, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (EN.Certificate.SharedKeys.v21566, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove215), (EN.Certificate.SharedKeys.v23232, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove216), (EN.Certificate.SharedKeys.v23262, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove217), (EN.Certificate.SharedKeys.v30915, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (EN.Certificate.SharedKeys.v23276, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove219), (EN.Certificate.SharedKeys.v30921, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove220), (EN.Certificate.SharedKeys.v31001, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove221), (EN.Certificate.SharedKeys.v37897, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (EN.Certificate.SharedKeys.v23276, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove223), (EN.Certificate.SharedKeys.v30921, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove224), (EN.Certificate.SharedKeys.v31001, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove225), (EN.Certificate.SharedKeys.v37897, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (EN.Certificate.SharedKeys.v31016, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove227), (EN.Certificate.SharedKeys.v37911, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove228), (EN.Certificate.SharedKeys.v38023, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove229), (EN.Certificate.SharedKeys.v43672, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (EN.Certificate.SharedKeys.v43743, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove231), (EN.Certificate.SharedKeys.v43828, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (EN.Certificate.SharedKeys.v43854, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (EN.Certificate.SharedKeys.v43908, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (EN.Certificate.SharedKeys.v43857, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove311), (EN.Certificate.SharedKeys.v43912, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (EN.Certificate.SharedKeys.v43959, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (EN.Certificate.SharedKeys.v44020, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (EN.Certificate.SharedKeys.v43857, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove312), (EN.Certificate.SharedKeys.v43912, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (EN.Certificate.SharedKeys.v43959, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (EN.Certificate.SharedKeys.v44020, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (EN.Certificate.SharedKeys.v43965, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove243), (EN.Certificate.SharedKeys.v44026, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (EN.Certificate.SharedKeys.v44078, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (EN.Certificate.SharedKeys.v44142, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11982 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (339591) 33554432, #[(⟨6, 5873, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11986, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (EN.Certificate.SharedKeys.v21672, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove247), (EN.Certificate.SharedKeys.v23232, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove216), (EN.Certificate.SharedKeys.v25086, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove248), (EN.Certificate.SharedKeys.v30915, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (EN.Certificate.SharedKeys.v25101, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove249), (EN.Certificate.SharedKeys.v30921, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove220), (EN.Certificate.SharedKeys.v34750, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove250), (EN.Certificate.SharedKeys.v37897, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (EN.Certificate.SharedKeys.v25101, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove251), (EN.Certificate.SharedKeys.v30921, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove224), (EN.Certificate.SharedKeys.v34750, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove252), (EN.Certificate.SharedKeys.v37897, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (EN.Certificate.SharedKeys.v34763, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove253), (EN.Certificate.SharedKeys.v37911, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove228), (EN.Certificate.SharedKeys.v43651, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove254), (EN.Certificate.SharedKeys.v43672, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (EN.Certificate.SharedKeys.v23574, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove255), (EN.Certificate.SharedKeys.v43828, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (EN.Certificate.SharedKeys.v32418, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (EN.Certificate.SharedKeys.v43908, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (EN.Certificate.SharedKeys.v32427, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove257), (EN.Certificate.SharedKeys.v43912, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (EN.Certificate.SharedKeys.v38610, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (EN.Certificate.SharedKeys.v44020, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (EN.Certificate.SharedKeys.v32427, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove259), (EN.Certificate.SharedKeys.v43912, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (EN.Certificate.SharedKeys.v38610, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (EN.Certificate.SharedKeys.v44020, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (EN.Certificate.SharedKeys.v38630, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove261), (EN.Certificate.SharedKeys.v44026, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (EN.Certificate.SharedKeys.v44089, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove262), (EN.Certificate.SharedKeys.v44142, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11982 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-338997) 67108864, #[(⟨6, 5873, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39534, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113640, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375932, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11985, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (EN.Certificate.SharedKeys.v21958, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove264), (EN.Certificate.SharedKeys.v23262, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove217), (EN.Certificate.SharedKeys.v25086, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove248), (EN.Certificate.SharedKeys.v30915, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove218), (EN.Certificate.SharedKeys.v28108, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove265), (EN.Certificate.SharedKeys.v31001, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove221), (EN.Certificate.SharedKeys.v34750, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove250), (EN.Certificate.SharedKeys.v37897, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (EN.Certificate.SharedKeys.v28108, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove266), (EN.Certificate.SharedKeys.v31001, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove225), (EN.Certificate.SharedKeys.v34750, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove252), (EN.Certificate.SharedKeys.v37897, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove226), (EN.Certificate.SharedKeys.v37867, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove267), (EN.Certificate.SharedKeys.v38023, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove229), (EN.Certificate.SharedKeys.v43651, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove254), (EN.Certificate.SharedKeys.v43672, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (EN.Certificate.SharedKeys.v31635, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove268), (EN.Certificate.SharedKeys.v43854, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (EN.Certificate.SharedKeys.v32418, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (EN.Certificate.SharedKeys.v43908, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (EN.Certificate.SharedKeys.v38353, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove269), (EN.Certificate.SharedKeys.v43959, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (EN.Certificate.SharedKeys.v38610, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (EN.Certificate.SharedKeys.v44020, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (EN.Certificate.SharedKeys.v38353, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove270), (EN.Certificate.SharedKeys.v43959, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (EN.Certificate.SharedKeys.v38610, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (EN.Certificate.SharedKeys.v44020, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (EN.Certificate.SharedKeys.v44033, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove271), (EN.Certificate.SharedKeys.v44078, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (EN.Certificate.SharedKeys.v44089, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove262), (EN.Certificate.SharedKeys.v44142, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11982 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (33077) 16777216, #[(⟨6, 5873, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11984, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove282), (EN.Certificate.SharedKeys.v21985, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove283), (EN.Certificate.SharedKeys.v23276, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove219), (EN.Certificate.SharedKeys.v25101, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove249), (EN.Certificate.SharedKeys.v30921, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove220), (EN.Certificate.SharedKeys.v28108, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove265), (EN.Certificate.SharedKeys.v31001, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove221), (EN.Certificate.SharedKeys.v34750, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove250), (EN.Certificate.SharedKeys.v37897, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove222), (EN.Certificate.SharedKeys.v28134, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove284), (EN.Certificate.SharedKeys.v31016, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove227), (EN.Certificate.SharedKeys.v34763, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove253), (EN.Certificate.SharedKeys.v37911, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove228), (EN.Certificate.SharedKeys.v37867, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove267), (EN.Certificate.SharedKeys.v38023, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove229), (EN.Certificate.SharedKeys.v43651, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove254), (EN.Certificate.SharedKeys.v43672, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove230), (EN.Certificate.SharedKeys.v31639, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove273), (EN.Certificate.SharedKeys.v43857, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove311), (EN.Certificate.SharedKeys.v32427, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove257), (EN.Certificate.SharedKeys.v43912, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (EN.Certificate.SharedKeys.v38353, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove269), (EN.Certificate.SharedKeys.v43959, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (EN.Certificate.SharedKeys.v38610, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (EN.Certificate.SharedKeys.v44020, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (EN.Certificate.SharedKeys.v38364, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove275), (EN.Certificate.SharedKeys.v43965, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove243), (EN.Certificate.SharedKeys.v38630, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove261), (EN.Certificate.SharedKeys.v44026, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (EN.Certificate.SharedKeys.v44033, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove271), (EN.Certificate.SharedKeys.v44078, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (EN.Certificate.SharedKeys.v44089, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove262), (EN.Certificate.SharedKeys.v44142, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (33077) 16777216, #[(⟨6, 5873, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11982 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-284795) 4194304, #[(⟨6, 5873, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39920, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375909, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48702, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113974, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113974, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11983, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove214), (EN.Certificate.SharedKeys.v23208, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove272), (EN.Certificate.SharedKeys.v43743, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove231), (EN.Certificate.SharedKeys.v23574, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove255), (EN.Certificate.SharedKeys.v43828, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove232), (EN.Certificate.SharedKeys.v31635, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove268), (EN.Certificate.SharedKeys.v43854, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove233), (EN.Certificate.SharedKeys.v32418, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove256), (EN.Certificate.SharedKeys.v43908, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove234), (EN.Certificate.SharedKeys.v31639, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove273), (EN.Certificate.SharedKeys.v43857, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove311), (EN.Certificate.SharedKeys.v32427, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove257), (EN.Certificate.SharedKeys.v43912, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove236), (EN.Certificate.SharedKeys.v38353, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove269), (EN.Certificate.SharedKeys.v43959, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove237), (EN.Certificate.SharedKeys.v38610, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove258), (EN.Certificate.SharedKeys.v44020, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove238), (EN.Certificate.SharedKeys.v31639, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove274), (EN.Certificate.SharedKeys.v43857, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove312), (EN.Certificate.SharedKeys.v32427, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove259), (EN.Certificate.SharedKeys.v43912, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove240), (EN.Certificate.SharedKeys.v38353, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove270), (EN.Certificate.SharedKeys.v43959, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove241), (EN.Certificate.SharedKeys.v38610, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove260), (EN.Certificate.SharedKeys.v44020, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove242), (EN.Certificate.SharedKeys.v38364, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove275), (EN.Certificate.SharedKeys.v43965, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove243), (EN.Certificate.SharedKeys.v38630, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove261), (EN.Certificate.SharedKeys.v44026, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove244), (EN.Certificate.SharedKeys.v44033, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove271), (EN.Certificate.SharedKeys.v44078, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove245), (EN.Certificate.SharedKeys.v44089, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove262), (EN.Certificate.SharedKeys.v44142, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove246)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00706 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1035257) 16777216, #[(⟨4, 63, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 63, 0, 1, #[2, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 1023, 0, 1, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00713, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove294), (EN.Certificate.SharedKeys.v02303, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove184), (EN.Certificate.SharedKeys.v03301, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove296), (EN.Certificate.SharedKeys.v03301, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove303), (EN.Certificate.SharedKeys.v03661, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove298), (EN.Certificate.SharedKeys.v03367, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove304), (EN.Certificate.SharedKeys.v03680, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove300), (EN.Certificate.SharedKeys.v03680, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove305), (EN.Certificate.SharedKeys.v03775, EN.Certificate.ReplayDegreeMaskMoves.Rows13824.maskMove302)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayDegreeRows.Rows14000
end
