module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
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
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayDegreeMaskMoves.Rows08256
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923
public import EN.Certificate.ReplayPreparedTargets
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
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P037
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P050
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows08384

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07103 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (169359) 67108864, #[(⟨6, 923, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42415, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44010, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44463, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44473, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44477, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58997, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07107, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (EN.Certificate.SharedKeys.v17035, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove230), (EN.Certificate.SharedKeys.v17466, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove199), (EN.Certificate.SharedKeys.v19438, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove231), (EN.Certificate.SharedKeys.v20065, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove201), (EN.Certificate.SharedKeys.v20118, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove232), (EN.Certificate.SharedKeys.v20238, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove203), (EN.Certificate.SharedKeys.v23667, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove233), (EN.Certificate.SharedKeys.v23730, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove205), (EN.Certificate.SharedKeys.v24715, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove234), (EN.Certificate.SharedKeys.v25087, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove207), (EN.Certificate.SharedKeys.v26600, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove235), (EN.Certificate.SharedKeys.v28191, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove209), (EN.Certificate.SharedKeys.v28480, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove236), (EN.Certificate.SharedKeys.v28712, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove211), (EN.Certificate.SharedKeys.v32643, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove237), (EN.Certificate.SharedKeys.v32776, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (EN.Certificate.SharedKeys.v24715, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove238), (EN.Certificate.SharedKeys.v25087, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove215), (EN.Certificate.SharedKeys.v26600, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove239), (EN.Certificate.SharedKeys.v28191, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove217), (EN.Certificate.SharedKeys.v28480, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove240), (EN.Certificate.SharedKeys.v28712, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove219), (EN.Certificate.SharedKeys.v32643, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove241), (EN.Certificate.SharedKeys.v32776, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (EN.Certificate.SharedKeys.v34717, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove242), (EN.Certificate.SharedKeys.v34752, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove223), (EN.Certificate.SharedKeys.v35139, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove243), (EN.Certificate.SharedKeys.v35170, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (EN.Certificate.SharedKeys.v35195, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove244), (EN.Certificate.SharedKeys.v35226, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (EN.Certificate.SharedKeys.v35377, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (EN.Certificate.SharedKeys.v35438, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07103 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (207399) 67108864, #[(⟨6, 923, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6641, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44010, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44463, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48052, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07106, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (EN.Certificate.SharedKeys.v17734, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove246), (EN.Certificate.SharedKeys.v19407, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove200), (EN.Certificate.SharedKeys.v19438, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove231), (EN.Certificate.SharedKeys.v20065, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove201), (EN.Certificate.SharedKeys.v23502, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove247), (EN.Certificate.SharedKeys.v23548, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove204), (EN.Certificate.SharedKeys.v23667, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove233), (EN.Certificate.SharedKeys.v23730, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove205), (EN.Certificate.SharedKeys.v22715, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove248), (EN.Certificate.SharedKeys.v26545, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove208), (EN.Certificate.SharedKeys.v26600, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove235), (EN.Certificate.SharedKeys.v28191, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove209), (EN.Certificate.SharedKeys.v32156, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove249), (EN.Certificate.SharedKeys.v32267, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove212), (EN.Certificate.SharedKeys.v32643, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove237), (EN.Certificate.SharedKeys.v32776, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (EN.Certificate.SharedKeys.v22715, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove250), (EN.Certificate.SharedKeys.v26545, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove216), (EN.Certificate.SharedKeys.v26600, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove239), (EN.Certificate.SharedKeys.v28191, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove217), (EN.Certificate.SharedKeys.v32156, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove251), (EN.Certificate.SharedKeys.v32267, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove220), (EN.Certificate.SharedKeys.v32643, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove241), (EN.Certificate.SharedKeys.v32776, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (EN.Certificate.SharedKeys.v30491, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove252), (EN.Certificate.SharedKeys.v34872, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove224), (EN.Certificate.SharedKeys.v35139, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove243), (EN.Certificate.SharedKeys.v35170, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (EN.Certificate.SharedKeys.v35275, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove253), (EN.Certificate.SharedKeys.v35326, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (EN.Certificate.SharedKeys.v35377, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (EN.Certificate.SharedKeys.v35438, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07103 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (580555) 67108864, #[(⟨6, 923, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7152, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44349, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44473, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44477, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59066, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07105, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (EN.Certificate.SharedKeys.v19393, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove254), (EN.Certificate.SharedKeys.v19905, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove202), (EN.Certificate.SharedKeys.v20118, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove232), (EN.Certificate.SharedKeys.v20238, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove203), (EN.Certificate.SharedKeys.v23502, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove247), (EN.Certificate.SharedKeys.v23548, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove204), (EN.Certificate.SharedKeys.v23667, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove233), (EN.Certificate.SharedKeys.v23730, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove205), (EN.Certificate.SharedKeys.v27513, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove255), (EN.Certificate.SharedKeys.v27638, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove210), (EN.Certificate.SharedKeys.v28480, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove236), (EN.Certificate.SharedKeys.v28712, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove211), (EN.Certificate.SharedKeys.v32156, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove249), (EN.Certificate.SharedKeys.v32267, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove212), (EN.Certificate.SharedKeys.v32643, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove237), (EN.Certificate.SharedKeys.v32776, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (EN.Certificate.SharedKeys.v27513, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove256), (EN.Certificate.SharedKeys.v27638, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove218), (EN.Certificate.SharedKeys.v28480, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove240), (EN.Certificate.SharedKeys.v28712, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove219), (EN.Certificate.SharedKeys.v32156, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove251), (EN.Certificate.SharedKeys.v32267, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove220), (EN.Certificate.SharedKeys.v32643, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove241), (EN.Certificate.SharedKeys.v32776, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (EN.Certificate.SharedKeys.v34928, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove257), (EN.Certificate.SharedKeys.v34970, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove226), (EN.Certificate.SharedKeys.v35195, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove244), (EN.Certificate.SharedKeys.v35226, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (EN.Certificate.SharedKeys.v35275, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove253), (EN.Certificate.SharedKeys.v35326, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (EN.Certificate.SharedKeys.v35377, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (EN.Certificate.SharedKeys.v35438, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07103 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-334841) 67108864, #[(⟨6, 923, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07104, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove258), (EN.Certificate.SharedKeys.v21845, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove259), (EN.Certificate.SharedKeys.v24518, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove206), (EN.Certificate.SharedKeys.v24715, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove234), (EN.Certificate.SharedKeys.v25087, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove207), (EN.Certificate.SharedKeys.v22715, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove248), (EN.Certificate.SharedKeys.v26545, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove208), (EN.Certificate.SharedKeys.v26600, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove235), (EN.Certificate.SharedKeys.v28191, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove209), (EN.Certificate.SharedKeys.v27513, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove255), (EN.Certificate.SharedKeys.v27638, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove210), (EN.Certificate.SharedKeys.v28480, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove236), (EN.Certificate.SharedKeys.v28712, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove211), (EN.Certificate.SharedKeys.v32156, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove249), (EN.Certificate.SharedKeys.v32267, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove212), (EN.Certificate.SharedKeys.v32643, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove237), (EN.Certificate.SharedKeys.v32776, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (EN.Certificate.SharedKeys.v28097, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove260), (EN.Certificate.SharedKeys.v34687, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove222), (EN.Certificate.SharedKeys.v34717, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove242), (EN.Certificate.SharedKeys.v34752, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove223), (EN.Certificate.SharedKeys.v30491, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove252), (EN.Certificate.SharedKeys.v34872, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove224), (EN.Certificate.SharedKeys.v35139, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove243), (EN.Certificate.SharedKeys.v35170, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (EN.Certificate.SharedKeys.v34928, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove257), (EN.Certificate.SharedKeys.v34970, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove226), (EN.Certificate.SharedKeys.v35195, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove244), (EN.Certificate.SharedKeys.v35226, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (EN.Certificate.SharedKeys.v35275, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove253), (EN.Certificate.SharedKeys.v35326, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (EN.Certificate.SharedKeys.v35377, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (EN.Certificate.SharedKeys.v35438, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-334841) 67108864, #[(⟨6, 923, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00560 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1272653) 33554432, #[(⟨4, 31, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[2, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00570, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove150), (EN.Certificate.SharedKeys.v01477, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove159), (EN.Certificate.SharedKeys.v01770, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove152), (EN.Certificate.SharedKeys.v02815, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove160), (EN.Certificate.SharedKeys.v03301, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove154), (EN.Certificate.SharedKeys.v02855, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove161), (EN.Certificate.SharedKeys.v03318, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove156), (EN.Certificate.SharedKeys.v03557, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove263), (EN.Certificate.SharedKeys.v03680, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove158)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00560 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-350537) 8388608, #[(⟨4, 31, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[1, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00566, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove150), (EN.Certificate.SharedKeys.v01509, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove151), (EN.Certificate.SharedKeys.v01770, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove152), (EN.Certificate.SharedKeys.v02871, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove153), (EN.Certificate.SharedKeys.v03301, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove154), (EN.Certificate.SharedKeys.v02892, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove155), (EN.Certificate.SharedKeys.v03318, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove156), (EN.Certificate.SharedKeys.v03571, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove157), (EN.Certificate.SharedKeys.v03680, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove158)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00560 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2257261) 67108864, #[(⟨4, 31, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00563, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove150), (EN.Certificate.SharedKeys.v02096, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove164), (EN.Certificate.SharedKeys.v02815, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove160), (EN.Certificate.SharedKeys.v02871, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove153), (EN.Certificate.SharedKeys.v03301, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove154), (EN.Certificate.SharedKeys.v03203, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove165), (EN.Certificate.SharedKeys.v03557, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove263), (EN.Certificate.SharedKeys.v03571, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove157), (EN.Certificate.SharedKeys.v03680, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove158)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00560 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-4796641) 67108864, #[(⟨4, 31, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[1, 0, 0, 1]⟩, -1), (⟨5, 187, 4, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00561, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove150), (EN.Certificate.SharedKeys.v02228, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove264), (EN.Certificate.SharedKeys.v02855, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove161), (EN.Certificate.SharedKeys.v02892, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove155), (EN.Certificate.SharedKeys.v03318, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove156), (EN.Certificate.SharedKeys.v03203, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove165), (EN.Certificate.SharedKeys.v03557, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove263), (EN.Certificate.SharedKeys.v03571, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove157), (EN.Certificate.SharedKeys.v03680, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove158)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01463 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-318673) 16777216, #[(⟨5, 63, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1759, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01478, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove159), (EN.Certificate.SharedKeys.v04133, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove166), (EN.Certificate.SharedKeys.v04378, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove167), (EN.Certificate.SharedKeys.v05694, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove168), (EN.Certificate.SharedKeys.v06818, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove169), (EN.Certificate.SharedKeys.v05706, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove170), (EN.Certificate.SharedKeys.v06825, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove171), (EN.Certificate.SharedKeys.v08490, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove265), (EN.Certificate.SharedKeys.v09370, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove173), (EN.Certificate.SharedKeys.v07311, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove174), (EN.Certificate.SharedKeys.v07888, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove175), (EN.Certificate.SharedKeys.v10065, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove176), (EN.Certificate.SharedKeys.v10740, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove177), (EN.Certificate.SharedKeys.v10079, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove178), (EN.Certificate.SharedKeys.v10754, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove179), (EN.Certificate.SharedKeys.v11308, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove180), (EN.Certificate.SharedKeys.v11643, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove181)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01463 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-130051) 67108864, #[(⟨5, 63, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 0, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 247, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01473, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove159), (EN.Certificate.SharedKeys.v04260, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove182), (EN.Certificate.SharedKeys.v04378, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove167), (EN.Certificate.SharedKeys.v06411, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove183), (EN.Certificate.SharedKeys.v06818, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove169), (EN.Certificate.SharedKeys.v06418, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove184), (EN.Certificate.SharedKeys.v06825, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove171), (EN.Certificate.SharedKeys.v09185, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove185), (EN.Certificate.SharedKeys.v09370, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove173), (EN.Certificate.SharedKeys.v07640, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove186), (EN.Certificate.SharedKeys.v07888, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove175), (EN.Certificate.SharedKeys.v10420, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove187), (EN.Certificate.SharedKeys.v10740, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove177), (EN.Certificate.SharedKeys.v10434, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove188), (EN.Certificate.SharedKeys.v10754, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove179), (EN.Certificate.SharedKeys.v11488, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove189), (EN.Certificate.SharedKeys.v11643, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove181)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01463 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (2085) 8388608, #[(⟨5, 63, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 923, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01464, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove159), (EN.Certificate.SharedKeys.v07113, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove190), (EN.Certificate.SharedKeys.v07311, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove174), (EN.Certificate.SharedKeys.v07640, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove186), (EN.Certificate.SharedKeys.v07888, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove175), (EN.Certificate.SharedKeys.v09808, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove191), (EN.Certificate.SharedKeys.v10065, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove176), (EN.Certificate.SharedKeys.v10420, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove187), (EN.Certificate.SharedKeys.v10740, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove177), (EN.Certificate.SharedKeys.v09822, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove192), (EN.Certificate.SharedKeys.v10079, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove178), (EN.Certificate.SharedKeys.v10434, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove188), (EN.Certificate.SharedKeys.v10754, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove179), (EN.Certificate.SharedKeys.v11083, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove193), (EN.Certificate.SharedKeys.v11308, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove180), (EN.Certificate.SharedKeys.v11488, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove189), (EN.Certificate.SharedKeys.v11643, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove181)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01463 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-399965) 67108864, #[(⟨5, 63, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 695, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01469, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove159), (EN.Certificate.SharedKeys.v05221, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove195), (EN.Certificate.SharedKeys.v05694, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove168), (EN.Certificate.SharedKeys.v06411, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove183), (EN.Certificate.SharedKeys.v06818, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove169), (EN.Certificate.SharedKeys.v08351, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove196), (EN.Certificate.SharedKeys.v08490, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove265), (EN.Certificate.SharedKeys.v09185, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove185), (EN.Certificate.SharedKeys.v09370, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove173), (EN.Certificate.SharedKeys.v09808, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove191), (EN.Certificate.SharedKeys.v10065, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove176), (EN.Certificate.SharedKeys.v10420, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove187), (EN.Certificate.SharedKeys.v10740, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove177), (EN.Certificate.SharedKeys.v11083, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove193), (EN.Certificate.SharedKeys.v11308, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove180), (EN.Certificate.SharedKeys.v11488, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove189), (EN.Certificate.SharedKeys.v11643, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove181)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01463 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-689981) 67108864, #[(⟨5, 63, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 0, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 695, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01466, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove159), (EN.Certificate.SharedKeys.v05270, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove266), (EN.Certificate.SharedKeys.v05706, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove170), (EN.Certificate.SharedKeys.v06418, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove184), (EN.Certificate.SharedKeys.v06825, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove171), (EN.Certificate.SharedKeys.v08351, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove196), (EN.Certificate.SharedKeys.v08490, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove265), (EN.Certificate.SharedKeys.v09185, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove185), (EN.Certificate.SharedKeys.v09370, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove173), (EN.Certificate.SharedKeys.v09822, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove192), (EN.Certificate.SharedKeys.v10079, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove178), (EN.Certificate.SharedKeys.v10434, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove188), (EN.Certificate.SharedKeys.v10754, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove179), (EN.Certificate.SharedKeys.v11083, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove193), (EN.Certificate.SharedKeys.v11308, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove180), (EN.Certificate.SharedKeys.v11488, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove189), (EN.Certificate.SharedKeys.v11643, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove181)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07109 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1371561) 33554432, #[(⟨6, 923, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07115, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (EN.Certificate.SharedKeys.v16793, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove198), (EN.Certificate.SharedKeys.v17467, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove199), (EN.Certificate.SharedKeys.v19423, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove200), (EN.Certificate.SharedKeys.v20067, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove201), (EN.Certificate.SharedKeys.v19906, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove202), (EN.Certificate.SharedKeys.v20239, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove203), (EN.Certificate.SharedKeys.v23549, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove204), (EN.Certificate.SharedKeys.v23731, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove205), (EN.Certificate.SharedKeys.v24517, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove206), (EN.Certificate.SharedKeys.v25088, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove207), (EN.Certificate.SharedKeys.v26570, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove208), (EN.Certificate.SharedKeys.v28193, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove209), (EN.Certificate.SharedKeys.v27637, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove210), (EN.Certificate.SharedKeys.v28711, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove211), (EN.Certificate.SharedKeys.v32268, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove212), (EN.Certificate.SharedKeys.v32777, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (EN.Certificate.SharedKeys.v24520, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove214), (EN.Certificate.SharedKeys.v25089, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove215), (EN.Certificate.SharedKeys.v26572, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove216), (EN.Certificate.SharedKeys.v28194, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove217), (EN.Certificate.SharedKeys.v27639, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove218), (EN.Certificate.SharedKeys.v28713, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove219), (EN.Certificate.SharedKeys.v32269, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove220), (EN.Certificate.SharedKeys.v32778, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (EN.Certificate.SharedKeys.v34688, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove267), (EN.Certificate.SharedKeys.v34753, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove223), (EN.Certificate.SharedKeys.v34873, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove224), (EN.Certificate.SharedKeys.v35171, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (EN.Certificate.SharedKeys.v34971, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove226), (EN.Certificate.SharedKeys.v35227, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (EN.Certificate.SharedKeys.v35327, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (EN.Certificate.SharedKeys.v35439, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07109 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (284467) 67108864, #[(⟨6, 923, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07114, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (EN.Certificate.SharedKeys.v17036, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove230), (EN.Certificate.SharedKeys.v17467, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove199), (EN.Certificate.SharedKeys.v19456, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove231), (EN.Certificate.SharedKeys.v20067, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove201), (EN.Certificate.SharedKeys.v20119, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove232), (EN.Certificate.SharedKeys.v20239, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove203), (EN.Certificate.SharedKeys.v23668, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove233), (EN.Certificate.SharedKeys.v23731, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove205), (EN.Certificate.SharedKeys.v24716, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove234), (EN.Certificate.SharedKeys.v25088, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove207), (EN.Certificate.SharedKeys.v26628, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove235), (EN.Certificate.SharedKeys.v28193, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove209), (EN.Certificate.SharedKeys.v28479, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove236), (EN.Certificate.SharedKeys.v28711, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove211), (EN.Certificate.SharedKeys.v32644, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove237), (EN.Certificate.SharedKeys.v32777, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (EN.Certificate.SharedKeys.v24717, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove238), (EN.Certificate.SharedKeys.v25089, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove215), (EN.Certificate.SharedKeys.v26629, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove239), (EN.Certificate.SharedKeys.v28194, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove217), (EN.Certificate.SharedKeys.v28481, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove240), (EN.Certificate.SharedKeys.v28713, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove219), (EN.Certificate.SharedKeys.v32645, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove241), (EN.Certificate.SharedKeys.v32778, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (EN.Certificate.SharedKeys.v34718, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove242), (EN.Certificate.SharedKeys.v34753, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove223), (EN.Certificate.SharedKeys.v35140, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove243), (EN.Certificate.SharedKeys.v35171, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (EN.Certificate.SharedKeys.v35196, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove244), (EN.Certificate.SharedKeys.v35227, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (EN.Certificate.SharedKeys.v35378, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (EN.Certificate.SharedKeys.v35439, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows08384
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08400

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07109 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1286419) 33554432, #[(⟨6, 923, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6641, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07113, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (EN.Certificate.SharedKeys.v17743, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove246), (EN.Certificate.SharedKeys.v19423, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove200), (EN.Certificate.SharedKeys.v19456, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove231), (EN.Certificate.SharedKeys.v20067, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove201), (EN.Certificate.SharedKeys.v23503, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove247), (EN.Certificate.SharedKeys.v23549, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove204), (EN.Certificate.SharedKeys.v23668, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove233), (EN.Certificate.SharedKeys.v23731, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove205), (EN.Certificate.SharedKeys.v22736, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove248), (EN.Certificate.SharedKeys.v26570, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove208), (EN.Certificate.SharedKeys.v26628, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove235), (EN.Certificate.SharedKeys.v28193, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove209), (EN.Certificate.SharedKeys.v32157, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove249), (EN.Certificate.SharedKeys.v32268, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove212), (EN.Certificate.SharedKeys.v32644, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove237), (EN.Certificate.SharedKeys.v32777, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (EN.Certificate.SharedKeys.v22749, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove250), (EN.Certificate.SharedKeys.v26572, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove216), (EN.Certificate.SharedKeys.v26629, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove239), (EN.Certificate.SharedKeys.v28194, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove217), (EN.Certificate.SharedKeys.v32158, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove251), (EN.Certificate.SharedKeys.v32269, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove220), (EN.Certificate.SharedKeys.v32645, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove241), (EN.Certificate.SharedKeys.v32778, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (EN.Certificate.SharedKeys.v30509, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove252), (EN.Certificate.SharedKeys.v34873, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove224), (EN.Certificate.SharedKeys.v35140, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove243), (EN.Certificate.SharedKeys.v35171, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (EN.Certificate.SharedKeys.v35276, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove253), (EN.Certificate.SharedKeys.v35327, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (EN.Certificate.SharedKeys.v35378, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (EN.Certificate.SharedKeys.v35439, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07109 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2480151) 33554432, #[(⟨6, 923, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7152, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07112, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (EN.Certificate.SharedKeys.v19392, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove254), (EN.Certificate.SharedKeys.v19906, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove202), (EN.Certificate.SharedKeys.v20119, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove232), (EN.Certificate.SharedKeys.v20239, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove203), (EN.Certificate.SharedKeys.v23503, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove247), (EN.Certificate.SharedKeys.v23549, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove204), (EN.Certificate.SharedKeys.v23668, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove233), (EN.Certificate.SharedKeys.v23731, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove205), (EN.Certificate.SharedKeys.v27511, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove255), (EN.Certificate.SharedKeys.v27637, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove210), (EN.Certificate.SharedKeys.v28479, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove236), (EN.Certificate.SharedKeys.v28711, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove211), (EN.Certificate.SharedKeys.v32157, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove249), (EN.Certificate.SharedKeys.v32268, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove212), (EN.Certificate.SharedKeys.v32644, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove237), (EN.Certificate.SharedKeys.v32777, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (EN.Certificate.SharedKeys.v27512, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove256), (EN.Certificate.SharedKeys.v27639, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove218), (EN.Certificate.SharedKeys.v28481, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove240), (EN.Certificate.SharedKeys.v28713, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove219), (EN.Certificate.SharedKeys.v32158, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove251), (EN.Certificate.SharedKeys.v32269, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove220), (EN.Certificate.SharedKeys.v32645, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove241), (EN.Certificate.SharedKeys.v32778, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (EN.Certificate.SharedKeys.v34929, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove257), (EN.Certificate.SharedKeys.v34971, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove226), (EN.Certificate.SharedKeys.v35196, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove244), (EN.Certificate.SharedKeys.v35227, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (EN.Certificate.SharedKeys.v35276, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove253), (EN.Certificate.SharedKeys.v35327, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (EN.Certificate.SharedKeys.v35378, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (EN.Certificate.SharedKeys.v35439, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07109 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2828103) 67108864, #[(⟨6, 923, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39526, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07111, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (EN.Certificate.SharedKeys.v21827, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove259), (EN.Certificate.SharedKeys.v24517, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove206), (EN.Certificate.SharedKeys.v24716, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove234), (EN.Certificate.SharedKeys.v25088, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove207), (EN.Certificate.SharedKeys.v22736, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove248), (EN.Certificate.SharedKeys.v26570, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove208), (EN.Certificate.SharedKeys.v26628, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove235), (EN.Certificate.SharedKeys.v28193, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove209), (EN.Certificate.SharedKeys.v27511, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove255), (EN.Certificate.SharedKeys.v27637, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove210), (EN.Certificate.SharedKeys.v28479, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove236), (EN.Certificate.SharedKeys.v28711, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove211), (EN.Certificate.SharedKeys.v32157, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove249), (EN.Certificate.SharedKeys.v32268, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove212), (EN.Certificate.SharedKeys.v32644, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove237), (EN.Certificate.SharedKeys.v32777, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (EN.Certificate.SharedKeys.v28082, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove260), (EN.Certificate.SharedKeys.v34688, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove267), (EN.Certificate.SharedKeys.v34718, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove242), (EN.Certificate.SharedKeys.v34753, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove223), (EN.Certificate.SharedKeys.v30509, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove252), (EN.Certificate.SharedKeys.v34873, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove224), (EN.Certificate.SharedKeys.v35140, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove243), (EN.Certificate.SharedKeys.v35171, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (EN.Certificate.SharedKeys.v34929, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove257), (EN.Certificate.SharedKeys.v34971, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove226), (EN.Certificate.SharedKeys.v35196, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove244), (EN.Certificate.SharedKeys.v35227, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (EN.Certificate.SharedKeys.v35276, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove253), (EN.Certificate.SharedKeys.v35327, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (EN.Certificate.SharedKeys.v35378, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (EN.Certificate.SharedKeys.v35439, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07109 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (27565) 33554432, #[(⟨6, 923, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07110, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (EN.Certificate.SharedKeys.v21853, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove268), (EN.Certificate.SharedKeys.v24520, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove214), (EN.Certificate.SharedKeys.v24717, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove238), (EN.Certificate.SharedKeys.v25089, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove215), (EN.Certificate.SharedKeys.v22749, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove250), (EN.Certificate.SharedKeys.v26572, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove216), (EN.Certificate.SharedKeys.v26629, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove239), (EN.Certificate.SharedKeys.v28194, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove217), (EN.Certificate.SharedKeys.v27512, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove256), (EN.Certificate.SharedKeys.v27639, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove218), (EN.Certificate.SharedKeys.v28481, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove240), (EN.Certificate.SharedKeys.v28713, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove219), (EN.Certificate.SharedKeys.v32158, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove251), (EN.Certificate.SharedKeys.v32269, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove220), (EN.Certificate.SharedKeys.v32645, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove241), (EN.Certificate.SharedKeys.v32778, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (EN.Certificate.SharedKeys.v28082, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove260), (EN.Certificate.SharedKeys.v34688, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove267), (EN.Certificate.SharedKeys.v34718, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove242), (EN.Certificate.SharedKeys.v34753, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove223), (EN.Certificate.SharedKeys.v30509, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove252), (EN.Certificate.SharedKeys.v34873, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove224), (EN.Certificate.SharedKeys.v35140, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove243), (EN.Certificate.SharedKeys.v35171, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (EN.Certificate.SharedKeys.v34929, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove257), (EN.Certificate.SharedKeys.v34971, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove226), (EN.Certificate.SharedKeys.v35196, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove244), (EN.Certificate.SharedKeys.v35227, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (EN.Certificate.SharedKeys.v35276, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove253), (EN.Certificate.SharedKeys.v35327, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (EN.Certificate.SharedKeys.v35378, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (EN.Certificate.SharedKeys.v35439, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00550 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2374691) 67108864, #[(⟨4, 31, 0, 1, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[0, 2, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00556, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove150), (EN.Certificate.SharedKeys.v01514, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove151), (EN.Certificate.SharedKeys.v01766, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove152), (EN.Certificate.SharedKeys.v02876, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove153), (EN.Certificate.SharedKeys.v03296, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove154), (EN.Certificate.SharedKeys.v02897, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove155), (EN.Certificate.SharedKeys.v03314, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove156), (EN.Certificate.SharedKeys.v03576, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove157), (EN.Certificate.SharedKeys.v03675, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove158)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00550 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-452873) 16777216, #[(⟨4, 31, 0, 1, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[1, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00566, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove150), (EN.Certificate.SharedKeys.v01472, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove159), (EN.Certificate.SharedKeys.v01766, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove152), (EN.Certificate.SharedKeys.v02810, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove269), (EN.Certificate.SharedKeys.v03296, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove154), (EN.Certificate.SharedKeys.v02850, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove161), (EN.Certificate.SharedKeys.v03314, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove156), (EN.Certificate.SharedKeys.v03551, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove263), (EN.Certificate.SharedKeys.v03675, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove158)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00550 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2786615) 67108864, #[(⟨4, 31, 0, 1, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[0, 1, 1, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00553, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove150), (EN.Certificate.SharedKeys.v02092, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove164), (EN.Certificate.SharedKeys.v02810, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove269), (EN.Certificate.SharedKeys.v02876, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove153), (EN.Certificate.SharedKeys.v03296, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove154), (EN.Certificate.SharedKeys.v03200, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove165), (EN.Certificate.SharedKeys.v03551, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove263), (EN.Certificate.SharedKeys.v03576, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove157), (EN.Certificate.SharedKeys.v03675, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove158)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00550 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1923447) 33554432, #[(⟨4, 31, 0, 1, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[0, 1, 0, 1]⟩, -1), (⟨5, 187, 4, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00551, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove150), (EN.Certificate.SharedKeys.v02224, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove264), (EN.Certificate.SharedKeys.v02850, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove161), (EN.Certificate.SharedKeys.v02897, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove155), (EN.Certificate.SharedKeys.v03314, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove156), (EN.Certificate.SharedKeys.v03200, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove165), (EN.Certificate.SharedKeys.v03551, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove263), (EN.Certificate.SharedKeys.v03576, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove157), (EN.Certificate.SharedKeys.v03675, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove158)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01500 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-528277) 33554432, #[(⟨5, 63, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1759, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01515, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove159), (EN.Certificate.SharedKeys.v04145, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove166), (EN.Certificate.SharedKeys.v04389, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove167), (EN.Certificate.SharedKeys.v05720, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove168), (EN.Certificate.SharedKeys.v06837, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove169), (EN.Certificate.SharedKeys.v05727, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove170), (EN.Certificate.SharedKeys.v06844, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove171), (EN.Certificate.SharedKeys.v08501, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove172), (EN.Certificate.SharedKeys.v09389, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove173), (EN.Certificate.SharedKeys.v07317, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove174), (EN.Certificate.SharedKeys.v07901, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove175), (EN.Certificate.SharedKeys.v10086, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove176), (EN.Certificate.SharedKeys.v10768, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove177), (EN.Certificate.SharedKeys.v10093, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove178), (EN.Certificate.SharedKeys.v10775, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove179), (EN.Certificate.SharedKeys.v11334, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove180), (EN.Certificate.SharedKeys.v11674, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove181)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01500 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (374891) 33554432, #[(⟨5, 63, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 247, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 255, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01510, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove159), (EN.Certificate.SharedKeys.v04261, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove270), (EN.Certificate.SharedKeys.v04389, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove167), (EN.Certificate.SharedKeys.v06432, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove183), (EN.Certificate.SharedKeys.v06837, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove169), (EN.Certificate.SharedKeys.v06446, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove184), (EN.Certificate.SharedKeys.v06844, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove171), (EN.Certificate.SharedKeys.v09204, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove185), (EN.Certificate.SharedKeys.v09389, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove173), (EN.Certificate.SharedKeys.v07641, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove271), (EN.Certificate.SharedKeys.v07901, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove175), (EN.Certificate.SharedKeys.v10448, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove187), (EN.Certificate.SharedKeys.v10768, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove177), (EN.Certificate.SharedKeys.v10455, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove188), (EN.Certificate.SharedKeys.v10775, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove179), (EN.Certificate.SharedKeys.v11519, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove189), (EN.Certificate.SharedKeys.v11674, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove181)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01500 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1140217) 67108864, #[(⟨5, 63, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 0, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 923, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01501, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove159), (EN.Certificate.SharedKeys.v07120, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove190), (EN.Certificate.SharedKeys.v07317, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove174), (EN.Certificate.SharedKeys.v07641, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove271), (EN.Certificate.SharedKeys.v07901, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove175), (EN.Certificate.SharedKeys.v09829, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove191), (EN.Certificate.SharedKeys.v10086, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove176), (EN.Certificate.SharedKeys.v10448, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove187), (EN.Certificate.SharedKeys.v10768, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove177), (EN.Certificate.SharedKeys.v09836, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove192), (EN.Certificate.SharedKeys.v10093, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove178), (EN.Certificate.SharedKeys.v10455, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove188), (EN.Certificate.SharedKeys.v10775, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove179), (EN.Certificate.SharedKeys.v11109, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove193), (EN.Certificate.SharedKeys.v11334, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove180), (EN.Certificate.SharedKeys.v11519, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove189), (EN.Certificate.SharedKeys.v11674, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove181)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01500 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (223867) 67108864, #[(⟨5, 63, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 695, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01506, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove159), (EN.Certificate.SharedKeys.v05284, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove195), (EN.Certificate.SharedKeys.v05720, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove168), (EN.Certificate.SharedKeys.v06432, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove183), (EN.Certificate.SharedKeys.v06837, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove169), (EN.Certificate.SharedKeys.v08405, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove196), (EN.Certificate.SharedKeys.v08501, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove172), (EN.Certificate.SharedKeys.v09204, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove185), (EN.Certificate.SharedKeys.v09389, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove173), (EN.Certificate.SharedKeys.v09829, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove191), (EN.Certificate.SharedKeys.v10086, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove176), (EN.Certificate.SharedKeys.v10448, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove187), (EN.Certificate.SharedKeys.v10768, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove177), (EN.Certificate.SharedKeys.v11109, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove193), (EN.Certificate.SharedKeys.v11334, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove180), (EN.Certificate.SharedKeys.v11519, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove189), (EN.Certificate.SharedKeys.v11674, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove181)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01500 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1681) 2097152, #[(⟨5, 63, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 0, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 695, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01503, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove159), (EN.Certificate.SharedKeys.v05298, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove266), (EN.Certificate.SharedKeys.v05727, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove170), (EN.Certificate.SharedKeys.v06446, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove184), (EN.Certificate.SharedKeys.v06844, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove171), (EN.Certificate.SharedKeys.v08405, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove196), (EN.Certificate.SharedKeys.v08501, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove172), (EN.Certificate.SharedKeys.v09204, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove185), (EN.Certificate.SharedKeys.v09389, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove173), (EN.Certificate.SharedKeys.v09836, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove192), (EN.Certificate.SharedKeys.v10093, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove178), (EN.Certificate.SharedKeys.v10455, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove188), (EN.Certificate.SharedKeys.v10775, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove179), (EN.Certificate.SharedKeys.v11109, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove193), (EN.Certificate.SharedKeys.v11334, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove180), (EN.Certificate.SharedKeys.v11519, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove189), (EN.Certificate.SharedKeys.v11674, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove181)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07116 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-163941) 16777216, #[(⟨6, 923, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07122, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (EN.Certificate.SharedKeys.v16795, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove198), (EN.Certificate.SharedKeys.v17468, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove199), (EN.Certificate.SharedKeys.v19425, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove200), (EN.Certificate.SharedKeys.v20069, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove201), (EN.Certificate.SharedKeys.v19907, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove202), (EN.Certificate.SharedKeys.v20241, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove203), (EN.Certificate.SharedKeys.v23550, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove204), (EN.Certificate.SharedKeys.v23733, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove205), (EN.Certificate.SharedKeys.v24521, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove206), (EN.Certificate.SharedKeys.v25090, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove207), (EN.Certificate.SharedKeys.v26573, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove208), (EN.Certificate.SharedKeys.v28196, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove209), (EN.Certificate.SharedKeys.v27640, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove210), (EN.Certificate.SharedKeys.v28715, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove211), (EN.Certificate.SharedKeys.v32270, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove212), (EN.Certificate.SharedKeys.v32780, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (EN.Certificate.SharedKeys.v24522, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove214), (EN.Certificate.SharedKeys.v25091, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove215), (EN.Certificate.SharedKeys.v26574, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove216), (EN.Certificate.SharedKeys.v28197, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove217), (EN.Certificate.SharedKeys.v27641, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove218), (EN.Certificate.SharedKeys.v28716, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove219), (EN.Certificate.SharedKeys.v32271, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove220), (EN.Certificate.SharedKeys.v32781, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (EN.Certificate.SharedKeys.v34689, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove222), (EN.Certificate.SharedKeys.v34755, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove223), (EN.Certificate.SharedKeys.v34876, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove224), (EN.Certificate.SharedKeys.v35175, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (EN.Certificate.SharedKeys.v34974, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove226), (EN.Certificate.SharedKeys.v35231, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (EN.Certificate.SharedKeys.v35328, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (EN.Certificate.SharedKeys.v35440, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07116 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (72625) 4194304, #[(⟨6, 923, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07121, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (EN.Certificate.SharedKeys.v17033, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove230), (EN.Certificate.SharedKeys.v17468, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove199), (EN.Certificate.SharedKeys.v19454, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove231), (EN.Certificate.SharedKeys.v20069, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove201), (EN.Certificate.SharedKeys.v20119, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove272), (EN.Certificate.SharedKeys.v20241, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove203), (EN.Certificate.SharedKeys.v23668, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove273), (EN.Certificate.SharedKeys.v23733, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove205), (EN.Certificate.SharedKeys.v24712, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove234), (EN.Certificate.SharedKeys.v25090, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove207), (EN.Certificate.SharedKeys.v26625, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove235), (EN.Certificate.SharedKeys.v28196, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove209), (EN.Certificate.SharedKeys.v28483, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove236), (EN.Certificate.SharedKeys.v28715, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove211), (EN.Certificate.SharedKeys.v32647, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove237), (EN.Certificate.SharedKeys.v32780, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (EN.Certificate.SharedKeys.v24714, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove238), (EN.Certificate.SharedKeys.v25091, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove215), (EN.Certificate.SharedKeys.v26627, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove239), (EN.Certificate.SharedKeys.v28197, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove217), (EN.Certificate.SharedKeys.v28484, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove240), (EN.Certificate.SharedKeys.v28716, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove219), (EN.Certificate.SharedKeys.v32648, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove241), (EN.Certificate.SharedKeys.v32781, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (EN.Certificate.SharedKeys.v34720, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove242), (EN.Certificate.SharedKeys.v34755, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove223), (EN.Certificate.SharedKeys.v35144, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove243), (EN.Certificate.SharedKeys.v35175, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (EN.Certificate.SharedKeys.v35200, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove244), (EN.Certificate.SharedKeys.v35231, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (EN.Certificate.SharedKeys.v35379, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (EN.Certificate.SharedKeys.v35440, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07116 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (47573) 67108864, #[(⟨6, 923, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6641, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07120, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (EN.Certificate.SharedKeys.v17744, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove246), (EN.Certificate.SharedKeys.v19425, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove200), (EN.Certificate.SharedKeys.v19454, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove231), (EN.Certificate.SharedKeys.v20069, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove201), (EN.Certificate.SharedKeys.v23504, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove247), (EN.Certificate.SharedKeys.v23550, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove204), (EN.Certificate.SharedKeys.v23668, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove273), (EN.Certificate.SharedKeys.v23733, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove205), (EN.Certificate.SharedKeys.v22741, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove248), (EN.Certificate.SharedKeys.v26573, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove208), (EN.Certificate.SharedKeys.v26625, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove235), (EN.Certificate.SharedKeys.v28196, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove209), (EN.Certificate.SharedKeys.v32159, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove249), (EN.Certificate.SharedKeys.v32270, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove212), (EN.Certificate.SharedKeys.v32647, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove237), (EN.Certificate.SharedKeys.v32780, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (EN.Certificate.SharedKeys.v22750, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove250), (EN.Certificate.SharedKeys.v26574, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove216), (EN.Certificate.SharedKeys.v26627, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove239), (EN.Certificate.SharedKeys.v28197, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove217), (EN.Certificate.SharedKeys.v32160, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove251), (EN.Certificate.SharedKeys.v32271, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove220), (EN.Certificate.SharedKeys.v32648, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove241), (EN.Certificate.SharedKeys.v32781, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (EN.Certificate.SharedKeys.v30514, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove252), (EN.Certificate.SharedKeys.v34876, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove224), (EN.Certificate.SharedKeys.v35144, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove243), (EN.Certificate.SharedKeys.v35175, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (EN.Certificate.SharedKeys.v35277, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove253), (EN.Certificate.SharedKeys.v35328, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (EN.Certificate.SharedKeys.v35379, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (EN.Certificate.SharedKeys.v35440, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows08400
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08416

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07116 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (274075) 33554432, #[(⟨6, 923, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7152, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07119, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (EN.Certificate.SharedKeys.v19394, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove254), (EN.Certificate.SharedKeys.v19907, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove202), (EN.Certificate.SharedKeys.v20119, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove272), (EN.Certificate.SharedKeys.v20241, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove203), (EN.Certificate.SharedKeys.v23504, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove247), (EN.Certificate.SharedKeys.v23550, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove204), (EN.Certificate.SharedKeys.v23668, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove273), (EN.Certificate.SharedKeys.v23733, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove205), (EN.Certificate.SharedKeys.v27516, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove255), (EN.Certificate.SharedKeys.v27640, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove210), (EN.Certificate.SharedKeys.v28483, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove236), (EN.Certificate.SharedKeys.v28715, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove211), (EN.Certificate.SharedKeys.v32159, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove249), (EN.Certificate.SharedKeys.v32270, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove212), (EN.Certificate.SharedKeys.v32647, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove237), (EN.Certificate.SharedKeys.v32780, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (EN.Certificate.SharedKeys.v27517, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove256), (EN.Certificate.SharedKeys.v27641, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove218), (EN.Certificate.SharedKeys.v28484, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove240), (EN.Certificate.SharedKeys.v28716, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove219), (EN.Certificate.SharedKeys.v32160, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove251), (EN.Certificate.SharedKeys.v32271, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove220), (EN.Certificate.SharedKeys.v32648, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove241), (EN.Certificate.SharedKeys.v32781, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (EN.Certificate.SharedKeys.v34932, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove257), (EN.Certificate.SharedKeys.v34974, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove226), (EN.Certificate.SharedKeys.v35200, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove244), (EN.Certificate.SharedKeys.v35231, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (EN.Certificate.SharedKeys.v35277, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove253), (EN.Certificate.SharedKeys.v35328, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (EN.Certificate.SharedKeys.v35379, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (EN.Certificate.SharedKeys.v35440, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07116 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (145569) 67108864, #[(⟨6, 923, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39526, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07118, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (EN.Certificate.SharedKeys.v21834, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove259), (EN.Certificate.SharedKeys.v24521, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove206), (EN.Certificate.SharedKeys.v24712, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove234), (EN.Certificate.SharedKeys.v25090, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove207), (EN.Certificate.SharedKeys.v22741, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove248), (EN.Certificate.SharedKeys.v26573, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove208), (EN.Certificate.SharedKeys.v26625, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove235), (EN.Certificate.SharedKeys.v28196, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove209), (EN.Certificate.SharedKeys.v27516, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove255), (EN.Certificate.SharedKeys.v27640, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove210), (EN.Certificate.SharedKeys.v28483, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove236), (EN.Certificate.SharedKeys.v28715, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove211), (EN.Certificate.SharedKeys.v32159, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove249), (EN.Certificate.SharedKeys.v32270, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove212), (EN.Certificate.SharedKeys.v32647, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove237), (EN.Certificate.SharedKeys.v32780, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (EN.Certificate.SharedKeys.v28089, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove260), (EN.Certificate.SharedKeys.v34689, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove222), (EN.Certificate.SharedKeys.v34720, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove242), (EN.Certificate.SharedKeys.v34755, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove223), (EN.Certificate.SharedKeys.v30514, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove252), (EN.Certificate.SharedKeys.v34876, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove224), (EN.Certificate.SharedKeys.v35144, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove243), (EN.Certificate.SharedKeys.v35175, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (EN.Certificate.SharedKeys.v34932, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove257), (EN.Certificate.SharedKeys.v34974, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove226), (EN.Certificate.SharedKeys.v35200, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove244), (EN.Certificate.SharedKeys.v35231, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (EN.Certificate.SharedKeys.v35277, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove253), (EN.Certificate.SharedKeys.v35328, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (EN.Certificate.SharedKeys.v35379, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (EN.Certificate.SharedKeys.v35440, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07116 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-114449) 33554432, #[(⟨6, 923, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07117, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (EN.Certificate.SharedKeys.v21854, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove268), (EN.Certificate.SharedKeys.v24522, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove214), (EN.Certificate.SharedKeys.v24714, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove238), (EN.Certificate.SharedKeys.v25091, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove215), (EN.Certificate.SharedKeys.v22750, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove250), (EN.Certificate.SharedKeys.v26574, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove216), (EN.Certificate.SharedKeys.v26627, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove239), (EN.Certificate.SharedKeys.v28197, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove217), (EN.Certificate.SharedKeys.v27517, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove256), (EN.Certificate.SharedKeys.v27641, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove218), (EN.Certificate.SharedKeys.v28484, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove240), (EN.Certificate.SharedKeys.v28716, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove219), (EN.Certificate.SharedKeys.v32160, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove251), (EN.Certificate.SharedKeys.v32271, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove220), (EN.Certificate.SharedKeys.v32648, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove241), (EN.Certificate.SharedKeys.v32781, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (EN.Certificate.SharedKeys.v28089, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove260), (EN.Certificate.SharedKeys.v34689, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove222), (EN.Certificate.SharedKeys.v34720, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove242), (EN.Certificate.SharedKeys.v34755, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove223), (EN.Certificate.SharedKeys.v30514, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove252), (EN.Certificate.SharedKeys.v34876, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove224), (EN.Certificate.SharedKeys.v35144, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove243), (EN.Certificate.SharedKeys.v35175, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (EN.Certificate.SharedKeys.v34932, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove257), (EN.Certificate.SharedKeys.v34974, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove226), (EN.Certificate.SharedKeys.v35200, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove244), (EN.Certificate.SharedKeys.v35231, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (EN.Certificate.SharedKeys.v35277, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove253), (EN.Certificate.SharedKeys.v35328, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (EN.Certificate.SharedKeys.v35379, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (EN.Certificate.SharedKeys.v35440, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07123 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (4889) 2097152, #[(⟨6, 923, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42415, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44463, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44349, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44477, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58935, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07128, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (EN.Certificate.SharedKeys.v16796, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove198), (EN.Certificate.SharedKeys.v17469, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove199), (EN.Certificate.SharedKeys.v19418, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove200), (EN.Certificate.SharedKeys.v20071, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove201), (EN.Certificate.SharedKeys.v19908, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove202), (EN.Certificate.SharedKeys.v20243, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove203), (EN.Certificate.SharedKeys.v23552, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove204), (EN.Certificate.SharedKeys.v23736, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove205), (EN.Certificate.SharedKeys.v24524, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove206), (EN.Certificate.SharedKeys.v25092, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove207), (EN.Certificate.SharedKeys.v26562, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove208), (EN.Certificate.SharedKeys.v28199, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove209), (EN.Certificate.SharedKeys.v27643, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove210), (EN.Certificate.SharedKeys.v28718, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove211), (EN.Certificate.SharedKeys.v32275, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove212), (EN.Certificate.SharedKeys.v32785, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (EN.Certificate.SharedKeys.v24524, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove214), (EN.Certificate.SharedKeys.v25092, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove215), (EN.Certificate.SharedKeys.v26562, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove216), (EN.Certificate.SharedKeys.v28199, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove217), (EN.Certificate.SharedKeys.v27643, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove218), (EN.Certificate.SharedKeys.v28718, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove219), (EN.Certificate.SharedKeys.v32275, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove220), (EN.Certificate.SharedKeys.v32785, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (EN.Certificate.SharedKeys.v34691, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove222), (EN.Certificate.SharedKeys.v34757, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove223), (EN.Certificate.SharedKeys.v34877, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove224), (EN.Certificate.SharedKeys.v35176, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (EN.Certificate.SharedKeys.v34975, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove226), (EN.Certificate.SharedKeys.v35232, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (EN.Certificate.SharedKeys.v35329, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (EN.Certificate.SharedKeys.v35441, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07123 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-367479) 33554432, #[(⟨6, 923, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42415, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44010, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44463, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44473, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44477, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58997, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07127, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (EN.Certificate.SharedKeys.v17037, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove230), (EN.Certificate.SharedKeys.v17469, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove199), (EN.Certificate.SharedKeys.v19449, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove231), (EN.Certificate.SharedKeys.v20071, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove201), (EN.Certificate.SharedKeys.v20120, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove272), (EN.Certificate.SharedKeys.v20243, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove203), (EN.Certificate.SharedKeys.v23670, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove273), (EN.Certificate.SharedKeys.v23736, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove205), (EN.Certificate.SharedKeys.v24718, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove234), (EN.Certificate.SharedKeys.v25092, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove207), (EN.Certificate.SharedKeys.v26617, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove235), (EN.Certificate.SharedKeys.v28199, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove209), (EN.Certificate.SharedKeys.v28486, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove236), (EN.Certificate.SharedKeys.v28718, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove211), (EN.Certificate.SharedKeys.v32652, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove237), (EN.Certificate.SharedKeys.v32785, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (EN.Certificate.SharedKeys.v24718, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove238), (EN.Certificate.SharedKeys.v25092, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove215), (EN.Certificate.SharedKeys.v26617, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove239), (EN.Certificate.SharedKeys.v28199, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove217), (EN.Certificate.SharedKeys.v28486, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove240), (EN.Certificate.SharedKeys.v28718, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove219), (EN.Certificate.SharedKeys.v32652, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove241), (EN.Certificate.SharedKeys.v32785, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (EN.Certificate.SharedKeys.v34722, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove242), (EN.Certificate.SharedKeys.v34757, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove223), (EN.Certificate.SharedKeys.v35145, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove243), (EN.Certificate.SharedKeys.v35176, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (EN.Certificate.SharedKeys.v35201, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove244), (EN.Certificate.SharedKeys.v35232, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (EN.Certificate.SharedKeys.v35380, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (EN.Certificate.SharedKeys.v35441, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07123 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-827225) 67108864, #[(⟨6, 923, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6641, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44010, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44463, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48052, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07126, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (EN.Certificate.SharedKeys.v17739, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove246), (EN.Certificate.SharedKeys.v19418, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove200), (EN.Certificate.SharedKeys.v19449, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove231), (EN.Certificate.SharedKeys.v20071, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove201), (EN.Certificate.SharedKeys.v23505, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove247), (EN.Certificate.SharedKeys.v23552, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove204), (EN.Certificate.SharedKeys.v23670, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove273), (EN.Certificate.SharedKeys.v23736, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove205), (EN.Certificate.SharedKeys.v22730, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove248), (EN.Certificate.SharedKeys.v26562, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove208), (EN.Certificate.SharedKeys.v26617, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove235), (EN.Certificate.SharedKeys.v28199, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove209), (EN.Certificate.SharedKeys.v32164, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove249), (EN.Certificate.SharedKeys.v32275, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove212), (EN.Certificate.SharedKeys.v32652, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove237), (EN.Certificate.SharedKeys.v32785, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (EN.Certificate.SharedKeys.v22730, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove250), (EN.Certificate.SharedKeys.v26562, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove216), (EN.Certificate.SharedKeys.v26617, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove239), (EN.Certificate.SharedKeys.v28199, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove217), (EN.Certificate.SharedKeys.v32164, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove251), (EN.Certificate.SharedKeys.v32275, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove220), (EN.Certificate.SharedKeys.v32652, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove241), (EN.Certificate.SharedKeys.v32785, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (EN.Certificate.SharedKeys.v30502, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove252), (EN.Certificate.SharedKeys.v34877, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove224), (EN.Certificate.SharedKeys.v35145, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove243), (EN.Certificate.SharedKeys.v35176, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (EN.Certificate.SharedKeys.v35278, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove253), (EN.Certificate.SharedKeys.v35329, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (EN.Certificate.SharedKeys.v35380, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (EN.Certificate.SharedKeys.v35441, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07123 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-563369) 33554432, #[(⟨6, 923, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7152, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44349, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44473, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44477, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59066, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07125, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (EN.Certificate.SharedKeys.v19382, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove254), (EN.Certificate.SharedKeys.v19908, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove202), (EN.Certificate.SharedKeys.v20120, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove272), (EN.Certificate.SharedKeys.v20243, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove203), (EN.Certificate.SharedKeys.v23505, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove247), (EN.Certificate.SharedKeys.v23552, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove204), (EN.Certificate.SharedKeys.v23670, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove273), (EN.Certificate.SharedKeys.v23736, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove205), (EN.Certificate.SharedKeys.v27515, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove255), (EN.Certificate.SharedKeys.v27643, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove210), (EN.Certificate.SharedKeys.v28486, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove236), (EN.Certificate.SharedKeys.v28718, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove211), (EN.Certificate.SharedKeys.v32164, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove249), (EN.Certificate.SharedKeys.v32275, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove212), (EN.Certificate.SharedKeys.v32652, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove237), (EN.Certificate.SharedKeys.v32785, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (EN.Certificate.SharedKeys.v27515, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove256), (EN.Certificate.SharedKeys.v27643, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove218), (EN.Certificate.SharedKeys.v28486, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove240), (EN.Certificate.SharedKeys.v28718, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove219), (EN.Certificate.SharedKeys.v32164, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove251), (EN.Certificate.SharedKeys.v32275, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove220), (EN.Certificate.SharedKeys.v32652, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove241), (EN.Certificate.SharedKeys.v32785, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (EN.Certificate.SharedKeys.v34933, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove257), (EN.Certificate.SharedKeys.v34975, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove226), (EN.Certificate.SharedKeys.v35201, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove244), (EN.Certificate.SharedKeys.v35232, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (EN.Certificate.SharedKeys.v35278, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove253), (EN.Certificate.SharedKeys.v35329, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (EN.Certificate.SharedKeys.v35380, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (EN.Certificate.SharedKeys.v35441, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07123 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (503177) 67108864, #[(⟨6, 923, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07124, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove258), (EN.Certificate.SharedKeys.v21849, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove259), (EN.Certificate.SharedKeys.v24524, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove206), (EN.Certificate.SharedKeys.v24718, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove234), (EN.Certificate.SharedKeys.v25092, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove207), (EN.Certificate.SharedKeys.v22730, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove248), (EN.Certificate.SharedKeys.v26562, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove208), (EN.Certificate.SharedKeys.v26617, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove235), (EN.Certificate.SharedKeys.v28199, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove209), (EN.Certificate.SharedKeys.v27515, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove255), (EN.Certificate.SharedKeys.v27643, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove210), (EN.Certificate.SharedKeys.v28486, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove236), (EN.Certificate.SharedKeys.v28718, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove211), (EN.Certificate.SharedKeys.v32164, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove249), (EN.Certificate.SharedKeys.v32275, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove212), (EN.Certificate.SharedKeys.v32652, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove237), (EN.Certificate.SharedKeys.v32785, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (EN.Certificate.SharedKeys.v28099, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove260), (EN.Certificate.SharedKeys.v34691, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove222), (EN.Certificate.SharedKeys.v34722, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove242), (EN.Certificate.SharedKeys.v34757, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove223), (EN.Certificate.SharedKeys.v30502, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove252), (EN.Certificate.SharedKeys.v34877, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove224), (EN.Certificate.SharedKeys.v35145, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove243), (EN.Certificate.SharedKeys.v35176, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (EN.Certificate.SharedKeys.v34933, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove257), (EN.Certificate.SharedKeys.v34975, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove226), (EN.Certificate.SharedKeys.v35201, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove244), (EN.Certificate.SharedKeys.v35232, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (EN.Certificate.SharedKeys.v35278, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove253), (EN.Certificate.SharedKeys.v35329, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (EN.Certificate.SharedKeys.v35380, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (EN.Certificate.SharedKeys.v35441, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (503177) 67108864, #[(⟨6, 923, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01621 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-17923) 8388608, #[(⟨5, 63, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 255, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1759, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01632, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove159), (EN.Certificate.SharedKeys.v04182, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove261), (EN.Certificate.SharedKeys.v04426, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove167), (EN.Certificate.SharedKeys.v05781, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove168), (EN.Certificate.SharedKeys.v06942, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove169), (EN.Certificate.SharedKeys.v05781, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove170), (EN.Certificate.SharedKeys.v06942, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove171), (EN.Certificate.SharedKeys.v08515, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove265), (EN.Certificate.SharedKeys.v09440, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove173), (EN.Certificate.SharedKeys.v07328, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove262), (EN.Certificate.SharedKeys.v07951, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove175), (EN.Certificate.SharedKeys.v10140, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove176), (EN.Certificate.SharedKeys.v10827, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove177), (EN.Certificate.SharedKeys.v10140, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove178), (EN.Certificate.SharedKeys.v10827, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove179), (EN.Certificate.SharedKeys.v11396, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove180), (EN.Certificate.SharedKeys.v11733, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove181)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01621 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-918153) 67108864, #[(⟨5, 63, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 247, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01628, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove159), (EN.Certificate.SharedKeys.v04309, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove182), (EN.Certificate.SharedKeys.v04426, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove167), (EN.Certificate.SharedKeys.v06551, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove183), (EN.Certificate.SharedKeys.v06942, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove169), (EN.Certificate.SharedKeys.v06551, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove184), (EN.Certificate.SharedKeys.v06942, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove171), (EN.Certificate.SharedKeys.v09273, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove185), (EN.Certificate.SharedKeys.v09440, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove173), (EN.Certificate.SharedKeys.v07650, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove186), (EN.Certificate.SharedKeys.v07951, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove175), (EN.Certificate.SharedKeys.v10532, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove187), (EN.Certificate.SharedKeys.v10827, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove177), (EN.Certificate.SharedKeys.v10532, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove188), (EN.Certificate.SharedKeys.v10827, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove179), (EN.Certificate.SharedKeys.v11578, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove189), (EN.Certificate.SharedKeys.v11733, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove181)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01621 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-389329) 16777216, #[(⟨5, 63, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 923, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01622, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove159), (EN.Certificate.SharedKeys.v07132, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove190), (EN.Certificate.SharedKeys.v07328, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove262), (EN.Certificate.SharedKeys.v07650, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove186), (EN.Certificate.SharedKeys.v07951, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove175), (EN.Certificate.SharedKeys.v09906, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove191), (EN.Certificate.SharedKeys.v10140, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove176), (EN.Certificate.SharedKeys.v10532, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove187), (EN.Certificate.SharedKeys.v10827, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove177), (EN.Certificate.SharedKeys.v09906, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove192), (EN.Certificate.SharedKeys.v10140, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove178), (EN.Certificate.SharedKeys.v10532, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove188), (EN.Certificate.SharedKeys.v10827, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove179), (EN.Certificate.SharedKeys.v11171, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove193), (EN.Certificate.SharedKeys.v11396, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove180), (EN.Certificate.SharedKeys.v11578, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove189), (EN.Certificate.SharedKeys.v11733, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove181)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01621 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-951677) 67108864, #[(⟨5, 63, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 695, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01624, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove194), (EN.Certificate.SharedKeys.v05340, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove195), (EN.Certificate.SharedKeys.v05781, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove168), (EN.Certificate.SharedKeys.v06551, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove183), (EN.Certificate.SharedKeys.v06942, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove169), (EN.Certificate.SharedKeys.v08419, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove196), (EN.Certificate.SharedKeys.v08515, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove265), (EN.Certificate.SharedKeys.v09273, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove185), (EN.Certificate.SharedKeys.v09440, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove173), (EN.Certificate.SharedKeys.v09906, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove191), (EN.Certificate.SharedKeys.v10140, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove176), (EN.Certificate.SharedKeys.v10532, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove187), (EN.Certificate.SharedKeys.v10827, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove177), (EN.Certificate.SharedKeys.v11171, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove193), (EN.Certificate.SharedKeys.v11396, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove180), (EN.Certificate.SharedKeys.v11578, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove189), (EN.Certificate.SharedKeys.v11733, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove181)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-951677) 67108864, #[(⟨5, 63, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 695, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07129 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1751975) 33554432, #[(⟨6, 923, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42415, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44463, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44349, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44477, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07134, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (EN.Certificate.SharedKeys.v16797, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove198), (EN.Certificate.SharedKeys.v17470, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove199), (EN.Certificate.SharedKeys.v19404, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove200), (EN.Certificate.SharedKeys.v20072, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove201), (EN.Certificate.SharedKeys.v19909, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove202), (EN.Certificate.SharedKeys.v20251, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove203), (EN.Certificate.SharedKeys.v23553, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove204), (EN.Certificate.SharedKeys.v23745, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove205), (EN.Certificate.SharedKeys.v24525, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove206), (EN.Certificate.SharedKeys.v25094, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove207), (EN.Certificate.SharedKeys.v26542, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove208), (EN.Certificate.SharedKeys.v28201, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove209), (EN.Certificate.SharedKeys.v27662, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove210), (EN.Certificate.SharedKeys.v28739, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove211), (EN.Certificate.SharedKeys.v32286, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove212), (EN.Certificate.SharedKeys.v32797, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (EN.Certificate.SharedKeys.v24525, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove214), (EN.Certificate.SharedKeys.v25094, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove215), (EN.Certificate.SharedKeys.v26542, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove216), (EN.Certificate.SharedKeys.v28201, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove217), (EN.Certificate.SharedKeys.v27662, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove218), (EN.Certificate.SharedKeys.v28739, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove219), (EN.Certificate.SharedKeys.v32286, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove220), (EN.Certificate.SharedKeys.v32797, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (EN.Certificate.SharedKeys.v34692, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove267), (EN.Certificate.SharedKeys.v34758, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove223), (EN.Certificate.SharedKeys.v34878, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove224), (EN.Certificate.SharedKeys.v35177, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (EN.Certificate.SharedKeys.v34976, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove226), (EN.Certificate.SharedKeys.v35233, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (EN.Certificate.SharedKeys.v35330, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (EN.Certificate.SharedKeys.v35442, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07129 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-428833) 67108864, #[(⟨6, 923, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42415, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44010, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44463, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44473, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44477, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58997, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07133, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (EN.Certificate.SharedKeys.v17049, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove230), (EN.Certificate.SharedKeys.v17470, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove199), (EN.Certificate.SharedKeys.v19435, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove231), (EN.Certificate.SharedKeys.v20072, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove201), (EN.Certificate.SharedKeys.v20121, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove232), (EN.Certificate.SharedKeys.v20251, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove203), (EN.Certificate.SharedKeys.v23671, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove233), (EN.Certificate.SharedKeys.v23745, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove205), (EN.Certificate.SharedKeys.v24741, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove234), (EN.Certificate.SharedKeys.v25094, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove207), (EN.Certificate.SharedKeys.v26597, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove235), (EN.Certificate.SharedKeys.v28201, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove209), (EN.Certificate.SharedKeys.v28497, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove236), (EN.Certificate.SharedKeys.v28739, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove211), (EN.Certificate.SharedKeys.v32653, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove237), (EN.Certificate.SharedKeys.v32797, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (EN.Certificate.SharedKeys.v24741, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove238), (EN.Certificate.SharedKeys.v25094, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove215), (EN.Certificate.SharedKeys.v26597, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove239), (EN.Certificate.SharedKeys.v28201, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove217), (EN.Certificate.SharedKeys.v28497, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove240), (EN.Certificate.SharedKeys.v28739, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove219), (EN.Certificate.SharedKeys.v32653, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove241), (EN.Certificate.SharedKeys.v32797, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (EN.Certificate.SharedKeys.v34723, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove242), (EN.Certificate.SharedKeys.v34758, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove223), (EN.Certificate.SharedKeys.v35146, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove243), (EN.Certificate.SharedKeys.v35177, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (EN.Certificate.SharedKeys.v35202, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove244), (EN.Certificate.SharedKeys.v35233, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (EN.Certificate.SharedKeys.v35381, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (EN.Certificate.SharedKeys.v35442, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08416
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08432

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07129 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (80903) 4194304, #[(⟨6, 923, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6641, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44010, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44463, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48052, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07132, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (EN.Certificate.SharedKeys.v17732, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove246), (EN.Certificate.SharedKeys.v19404, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove200), (EN.Certificate.SharedKeys.v19435, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove231), (EN.Certificate.SharedKeys.v20072, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove201), (EN.Certificate.SharedKeys.v23507, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove247), (EN.Certificate.SharedKeys.v23553, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove204), (EN.Certificate.SharedKeys.v23671, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove233), (EN.Certificate.SharedKeys.v23745, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove205), (EN.Certificate.SharedKeys.v22709, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove248), (EN.Certificate.SharedKeys.v26542, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove208), (EN.Certificate.SharedKeys.v26597, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove235), (EN.Certificate.SharedKeys.v28201, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove209), (EN.Certificate.SharedKeys.v32165, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove249), (EN.Certificate.SharedKeys.v32286, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove212), (EN.Certificate.SharedKeys.v32653, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove237), (EN.Certificate.SharedKeys.v32797, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (EN.Certificate.SharedKeys.v22709, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove250), (EN.Certificate.SharedKeys.v26542, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove216), (EN.Certificate.SharedKeys.v26597, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove239), (EN.Certificate.SharedKeys.v28201, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove217), (EN.Certificate.SharedKeys.v32165, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove251), (EN.Certificate.SharedKeys.v32286, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove220), (EN.Certificate.SharedKeys.v32653, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove241), (EN.Certificate.SharedKeys.v32797, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (EN.Certificate.SharedKeys.v30485, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove252), (EN.Certificate.SharedKeys.v34878, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove224), (EN.Certificate.SharedKeys.v35146, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove243), (EN.Certificate.SharedKeys.v35177, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (EN.Certificate.SharedKeys.v35279, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove253), (EN.Certificate.SharedKeys.v35330, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (EN.Certificate.SharedKeys.v35381, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (EN.Certificate.SharedKeys.v35442, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07129 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (44963) 67108864, #[(⟨6, 923, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7152, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44349, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44473, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44477, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59066, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07131, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (EN.Certificate.SharedKeys.v19400, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove254), (EN.Certificate.SharedKeys.v19909, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove202), (EN.Certificate.SharedKeys.v20121, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove232), (EN.Certificate.SharedKeys.v20251, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove203), (EN.Certificate.SharedKeys.v23507, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove247), (EN.Certificate.SharedKeys.v23553, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove204), (EN.Certificate.SharedKeys.v23671, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove233), (EN.Certificate.SharedKeys.v23745, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove205), (EN.Certificate.SharedKeys.v27534, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove255), (EN.Certificate.SharedKeys.v27662, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove210), (EN.Certificate.SharedKeys.v28497, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove236), (EN.Certificate.SharedKeys.v28739, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove211), (EN.Certificate.SharedKeys.v32165, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove249), (EN.Certificate.SharedKeys.v32286, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove212), (EN.Certificate.SharedKeys.v32653, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove237), (EN.Certificate.SharedKeys.v32797, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (EN.Certificate.SharedKeys.v27534, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove256), (EN.Certificate.SharedKeys.v27662, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove218), (EN.Certificate.SharedKeys.v28497, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove240), (EN.Certificate.SharedKeys.v28739, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove219), (EN.Certificate.SharedKeys.v32165, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove251), (EN.Certificate.SharedKeys.v32286, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove220), (EN.Certificate.SharedKeys.v32653, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove241), (EN.Certificate.SharedKeys.v32797, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (EN.Certificate.SharedKeys.v34934, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove257), (EN.Certificate.SharedKeys.v34976, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove226), (EN.Certificate.SharedKeys.v35202, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove244), (EN.Certificate.SharedKeys.v35233, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (EN.Certificate.SharedKeys.v35279, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove253), (EN.Certificate.SharedKeys.v35330, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (EN.Certificate.SharedKeys.v35381, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (EN.Certificate.SharedKeys.v35442, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07129 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1831103) 67108864, #[(⟨6, 923, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07130, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove258), (EN.Certificate.SharedKeys.v21843, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove259), (EN.Certificate.SharedKeys.v24525, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove206), (EN.Certificate.SharedKeys.v24741, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove234), (EN.Certificate.SharedKeys.v25094, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove207), (EN.Certificate.SharedKeys.v22709, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove248), (EN.Certificate.SharedKeys.v26542, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove208), (EN.Certificate.SharedKeys.v26597, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove235), (EN.Certificate.SharedKeys.v28201, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove209), (EN.Certificate.SharedKeys.v27534, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove255), (EN.Certificate.SharedKeys.v27662, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove210), (EN.Certificate.SharedKeys.v28497, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove236), (EN.Certificate.SharedKeys.v28739, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove211), (EN.Certificate.SharedKeys.v32165, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove249), (EN.Certificate.SharedKeys.v32286, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove212), (EN.Certificate.SharedKeys.v32653, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove237), (EN.Certificate.SharedKeys.v32797, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (EN.Certificate.SharedKeys.v28095, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove260), (EN.Certificate.SharedKeys.v34692, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove267), (EN.Certificate.SharedKeys.v34723, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove242), (EN.Certificate.SharedKeys.v34758, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove223), (EN.Certificate.SharedKeys.v30485, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove252), (EN.Certificate.SharedKeys.v34878, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove224), (EN.Certificate.SharedKeys.v35146, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove243), (EN.Certificate.SharedKeys.v35177, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (EN.Certificate.SharedKeys.v34934, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove257), (EN.Certificate.SharedKeys.v34976, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove226), (EN.Certificate.SharedKeys.v35202, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove244), (EN.Certificate.SharedKeys.v35233, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (EN.Certificate.SharedKeys.v35279, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove253), (EN.Certificate.SharedKeys.v35330, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (EN.Certificate.SharedKeys.v35381, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (EN.Certificate.SharedKeys.v35442, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1831103) 67108864, #[(⟨6, 923, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01558 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1717151) 67108864, #[(⟨5, 63, 1, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01573, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove159), (EN.Certificate.SharedKeys.v04163, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove261), (EN.Certificate.SharedKeys.v04407, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove167), (EN.Certificate.SharedKeys.v05713, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove274), (EN.Certificate.SharedKeys.v06876, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove169), (EN.Certificate.SharedKeys.v05753, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove275), (EN.Certificate.SharedKeys.v06917, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove171), (EN.Certificate.SharedKeys.v08495, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove265), (EN.Certificate.SharedKeys.v09414, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove173), (EN.Certificate.SharedKeys.v07340, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove262), (EN.Certificate.SharedKeys.v07958, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove175), (EN.Certificate.SharedKeys.v10119, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove176), (EN.Certificate.SharedKeys.v10801, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove177), (EN.Certificate.SharedKeys.v10146, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove276), (EN.Certificate.SharedKeys.v10833, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove277), (EN.Certificate.SharedKeys.v11354, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove180), (EN.Certificate.SharedKeys.v11694, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove181)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01558 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (1709121) 67108864, #[(⟨5, 63, 1, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 1, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 247, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01568, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove159), (EN.Certificate.SharedKeys.v04286, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove182), (EN.Certificate.SharedKeys.v04407, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove167), (EN.Certificate.SharedKeys.v06474, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove183), (EN.Certificate.SharedKeys.v06876, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove169), (EN.Certificate.SharedKeys.v06516, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove184), (EN.Certificate.SharedKeys.v06917, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove171), (EN.Certificate.SharedKeys.v09231, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove185), (EN.Certificate.SharedKeys.v09414, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove173), (EN.Certificate.SharedKeys.v07657, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove186), (EN.Certificate.SharedKeys.v07958, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove175), (EN.Certificate.SharedKeys.v10483, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove187), (EN.Certificate.SharedKeys.v10801, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove177), (EN.Certificate.SharedKeys.v10539, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove188), (EN.Certificate.SharedKeys.v10833, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove277), (EN.Certificate.SharedKeys.v11539, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove189), (EN.Certificate.SharedKeys.v11694, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove181)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01558 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-70699) 67108864, #[(⟨5, 63, 1, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 923, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01559, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove159), (EN.Certificate.SharedKeys.v07139, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove190), (EN.Certificate.SharedKeys.v07340, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove262), (EN.Certificate.SharedKeys.v07657, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove186), (EN.Certificate.SharedKeys.v07958, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove175), (EN.Certificate.SharedKeys.v09864, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove191), (EN.Certificate.SharedKeys.v10119, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove176), (EN.Certificate.SharedKeys.v10483, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove187), (EN.Certificate.SharedKeys.v10801, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove177), (EN.Certificate.SharedKeys.v09913, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove192), (EN.Certificate.SharedKeys.v10146, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove276), (EN.Certificate.SharedKeys.v10539, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove188), (EN.Certificate.SharedKeys.v10833, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove277), (EN.Certificate.SharedKeys.v11129, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove193), (EN.Certificate.SharedKeys.v11354, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove180), (EN.Certificate.SharedKeys.v11539, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove189), (EN.Certificate.SharedKeys.v11694, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove181)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01558 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-165095) 33554432, #[(⟨5, 63, 1, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 1, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 695, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01564, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove159), (EN.Certificate.SharedKeys.v05235, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove195), (EN.Certificate.SharedKeys.v05713, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove274), (EN.Certificate.SharedKeys.v06474, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove183), (EN.Certificate.SharedKeys.v06876, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove169), (EN.Certificate.SharedKeys.v08358, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove196), (EN.Certificate.SharedKeys.v08495, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove265), (EN.Certificate.SharedKeys.v09231, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove185), (EN.Certificate.SharedKeys.v09414, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove173), (EN.Certificate.SharedKeys.v09864, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove191), (EN.Certificate.SharedKeys.v10119, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove176), (EN.Certificate.SharedKeys.v10483, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove187), (EN.Certificate.SharedKeys.v10801, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove177), (EN.Certificate.SharedKeys.v11129, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove193), (EN.Certificate.SharedKeys.v11354, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove180), (EN.Certificate.SharedKeys.v11539, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove189), (EN.Certificate.SharedKeys.v11694, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove181)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01558 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-158437) 67108864, #[(⟨5, 63, 1, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 1, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 695, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01561, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove159), (EN.Certificate.SharedKeys.v05312, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove266), (EN.Certificate.SharedKeys.v05753, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove275), (EN.Certificate.SharedKeys.v06516, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove184), (EN.Certificate.SharedKeys.v06917, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove171), (EN.Certificate.SharedKeys.v08358, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove196), (EN.Certificate.SharedKeys.v08495, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove265), (EN.Certificate.SharedKeys.v09231, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove185), (EN.Certificate.SharedKeys.v09414, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove173), (EN.Certificate.SharedKeys.v09913, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove192), (EN.Certificate.SharedKeys.v10146, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove276), (EN.Certificate.SharedKeys.v10539, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove188), (EN.Certificate.SharedKeys.v10833, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove277), (EN.Certificate.SharedKeys.v11129, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove193), (EN.Certificate.SharedKeys.v11354, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove180), (EN.Certificate.SharedKeys.v11539, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove189), (EN.Certificate.SharedKeys.v11694, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove181)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07135 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2284707) 33554432, #[(⟨6, 923, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07141, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (EN.Certificate.SharedKeys.v16798, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove198), (EN.Certificate.SharedKeys.v17471, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove199), (EN.Certificate.SharedKeys.v19408, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove200), (EN.Certificate.SharedKeys.v20074, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove201), (EN.Certificate.SharedKeys.v19911, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove202), (EN.Certificate.SharedKeys.v20252, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove203), (EN.Certificate.SharedKeys.v23555, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove204), (EN.Certificate.SharedKeys.v23746, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove205), (EN.Certificate.SharedKeys.v24518, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove278), (EN.Certificate.SharedKeys.v25095, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove207), (EN.Certificate.SharedKeys.v26546, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove208), (EN.Certificate.SharedKeys.v28203, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove209), (EN.Certificate.SharedKeys.v27655, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove210), (EN.Certificate.SharedKeys.v28731, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove211), (EN.Certificate.SharedKeys.v32287, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove212), (EN.Certificate.SharedKeys.v32798, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (EN.Certificate.SharedKeys.v24526, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove279), (EN.Certificate.SharedKeys.v25096, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove215), (EN.Certificate.SharedKeys.v26548, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove216), (EN.Certificate.SharedKeys.v28204, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove217), (EN.Certificate.SharedKeys.v27663, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove218), (EN.Certificate.SharedKeys.v28740, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove219), (EN.Certificate.SharedKeys.v32288, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove220), (EN.Certificate.SharedKeys.v32799, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (EN.Certificate.SharedKeys.v34687, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove267), (EN.Certificate.SharedKeys.v34759, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove223), (EN.Certificate.SharedKeys.v34879, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove224), (EN.Certificate.SharedKeys.v35178, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (EN.Certificate.SharedKeys.v34977, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove226), (EN.Certificate.SharedKeys.v35234, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (EN.Certificate.SharedKeys.v35331, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (EN.Certificate.SharedKeys.v35443, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07135 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-384425) 67108864, #[(⟨6, 923, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07140, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (EN.Certificate.SharedKeys.v17050, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove230), (EN.Certificate.SharedKeys.v17471, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove199), (EN.Certificate.SharedKeys.v19441, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove231), (EN.Certificate.SharedKeys.v20074, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove201), (EN.Certificate.SharedKeys.v20122, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove232), (EN.Certificate.SharedKeys.v20252, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove203), (EN.Certificate.SharedKeys.v23672, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove233), (EN.Certificate.SharedKeys.v23746, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove205), (EN.Certificate.SharedKeys.v24742, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove234), (EN.Certificate.SharedKeys.v25095, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove207), (EN.Certificate.SharedKeys.v26604, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove235), (EN.Certificate.SharedKeys.v28203, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove209), (EN.Certificate.SharedKeys.v28489, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove236), (EN.Certificate.SharedKeys.v28731, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove211), (EN.Certificate.SharedKeys.v32654, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove237), (EN.Certificate.SharedKeys.v32798, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (EN.Certificate.SharedKeys.v24743, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove238), (EN.Certificate.SharedKeys.v25096, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove215), (EN.Certificate.SharedKeys.v26605, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove239), (EN.Certificate.SharedKeys.v28204, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove217), (EN.Certificate.SharedKeys.v28498, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove240), (EN.Certificate.SharedKeys.v28740, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove219), (EN.Certificate.SharedKeys.v32655, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove241), (EN.Certificate.SharedKeys.v32799, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (EN.Certificate.SharedKeys.v34724, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove242), (EN.Certificate.SharedKeys.v34759, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove223), (EN.Certificate.SharedKeys.v35147, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove243), (EN.Certificate.SharedKeys.v35178, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (EN.Certificate.SharedKeys.v35203, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove244), (EN.Certificate.SharedKeys.v35234, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (EN.Certificate.SharedKeys.v35382, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (EN.Certificate.SharedKeys.v35443, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07135 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1452241) 67108864, #[(⟨6, 923, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6641, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07139, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (EN.Certificate.SharedKeys.v17735, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove246), (EN.Certificate.SharedKeys.v19408, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove200), (EN.Certificate.SharedKeys.v19441, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove231), (EN.Certificate.SharedKeys.v20074, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove201), (EN.Certificate.SharedKeys.v23508, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove247), (EN.Certificate.SharedKeys.v23555, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove204), (EN.Certificate.SharedKeys.v23672, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove233), (EN.Certificate.SharedKeys.v23746, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove205), (EN.Certificate.SharedKeys.v22712, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove248), (EN.Certificate.SharedKeys.v26546, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove208), (EN.Certificate.SharedKeys.v26604, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove235), (EN.Certificate.SharedKeys.v28203, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove209), (EN.Certificate.SharedKeys.v32166, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove249), (EN.Certificate.SharedKeys.v32287, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove212), (EN.Certificate.SharedKeys.v32654, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove237), (EN.Certificate.SharedKeys.v32798, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (EN.Certificate.SharedKeys.v22716, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove250), (EN.Certificate.SharedKeys.v26548, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove216), (EN.Certificate.SharedKeys.v26605, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove239), (EN.Certificate.SharedKeys.v28204, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove217), (EN.Certificate.SharedKeys.v32167, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove251), (EN.Certificate.SharedKeys.v32288, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove220), (EN.Certificate.SharedKeys.v32655, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove241), (EN.Certificate.SharedKeys.v32799, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (EN.Certificate.SharedKeys.v30488, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove252), (EN.Certificate.SharedKeys.v34879, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove224), (EN.Certificate.SharedKeys.v35147, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove243), (EN.Certificate.SharedKeys.v35178, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (EN.Certificate.SharedKeys.v35280, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove253), (EN.Certificate.SharedKeys.v35331, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (EN.Certificate.SharedKeys.v35382, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (EN.Certificate.SharedKeys.v35443, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07135 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-568857) 8388608, #[(⟨6, 923, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7152, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07138, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (EN.Certificate.SharedKeys.v19397, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove254), (EN.Certificate.SharedKeys.v19911, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove202), (EN.Certificate.SharedKeys.v20122, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove232), (EN.Certificate.SharedKeys.v20252, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove203), (EN.Certificate.SharedKeys.v23508, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove247), (EN.Certificate.SharedKeys.v23555, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove204), (EN.Certificate.SharedKeys.v23672, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove233), (EN.Certificate.SharedKeys.v23746, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove205), (EN.Certificate.SharedKeys.v27521, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove255), (EN.Certificate.SharedKeys.v27655, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove210), (EN.Certificate.SharedKeys.v28489, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove236), (EN.Certificate.SharedKeys.v28731, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove211), (EN.Certificate.SharedKeys.v32166, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove249), (EN.Certificate.SharedKeys.v32287, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove212), (EN.Certificate.SharedKeys.v32654, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove237), (EN.Certificate.SharedKeys.v32798, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (EN.Certificate.SharedKeys.v27528, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove256), (EN.Certificate.SharedKeys.v27663, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove218), (EN.Certificate.SharedKeys.v28498, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove240), (EN.Certificate.SharedKeys.v28740, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove219), (EN.Certificate.SharedKeys.v32167, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove251), (EN.Certificate.SharedKeys.v32288, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove220), (EN.Certificate.SharedKeys.v32655, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove241), (EN.Certificate.SharedKeys.v32799, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (EN.Certificate.SharedKeys.v34935, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove257), (EN.Certificate.SharedKeys.v34977, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove226), (EN.Certificate.SharedKeys.v35203, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove244), (EN.Certificate.SharedKeys.v35234, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (EN.Certificate.SharedKeys.v35280, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove253), (EN.Certificate.SharedKeys.v35331, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (EN.Certificate.SharedKeys.v35382, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (EN.Certificate.SharedKeys.v35443, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07135 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1500579) 33554432, #[(⟨6, 923, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39526, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07137, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (EN.Certificate.SharedKeys.v21825, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove259), (EN.Certificate.SharedKeys.v24518, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove278), (EN.Certificate.SharedKeys.v24742, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove234), (EN.Certificate.SharedKeys.v25095, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove207), (EN.Certificate.SharedKeys.v22712, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove248), (EN.Certificate.SharedKeys.v26546, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove208), (EN.Certificate.SharedKeys.v26604, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove235), (EN.Certificate.SharedKeys.v28203, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove209), (EN.Certificate.SharedKeys.v27521, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove255), (EN.Certificate.SharedKeys.v27655, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove210), (EN.Certificate.SharedKeys.v28489, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove236), (EN.Certificate.SharedKeys.v28731, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove211), (EN.Certificate.SharedKeys.v32166, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove249), (EN.Certificate.SharedKeys.v32287, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove212), (EN.Certificate.SharedKeys.v32654, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove237), (EN.Certificate.SharedKeys.v32798, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (EN.Certificate.SharedKeys.v28080, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove260), (EN.Certificate.SharedKeys.v34687, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove267), (EN.Certificate.SharedKeys.v34724, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove242), (EN.Certificate.SharedKeys.v34759, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove223), (EN.Certificate.SharedKeys.v30488, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove252), (EN.Certificate.SharedKeys.v34879, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove224), (EN.Certificate.SharedKeys.v35147, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove243), (EN.Certificate.SharedKeys.v35178, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (EN.Certificate.SharedKeys.v34935, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove257), (EN.Certificate.SharedKeys.v34977, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove226), (EN.Certificate.SharedKeys.v35203, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove244), (EN.Certificate.SharedKeys.v35234, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (EN.Certificate.SharedKeys.v35280, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove253), (EN.Certificate.SharedKeys.v35331, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (EN.Certificate.SharedKeys.v35382, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (EN.Certificate.SharedKeys.v35443, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07135 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-283155) 16777216, #[(⟨6, 923, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07136, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (EN.Certificate.SharedKeys.v21846, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove268), (EN.Certificate.SharedKeys.v24526, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove279), (EN.Certificate.SharedKeys.v24743, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove238), (EN.Certificate.SharedKeys.v25096, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove215), (EN.Certificate.SharedKeys.v22716, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove250), (EN.Certificate.SharedKeys.v26548, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove216), (EN.Certificate.SharedKeys.v26605, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove239), (EN.Certificate.SharedKeys.v28204, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove217), (EN.Certificate.SharedKeys.v27528, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove256), (EN.Certificate.SharedKeys.v27663, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove218), (EN.Certificate.SharedKeys.v28498, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove240), (EN.Certificate.SharedKeys.v28740, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove219), (EN.Certificate.SharedKeys.v32167, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove251), (EN.Certificate.SharedKeys.v32288, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove220), (EN.Certificate.SharedKeys.v32655, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove241), (EN.Certificate.SharedKeys.v32799, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (EN.Certificate.SharedKeys.v28080, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove260), (EN.Certificate.SharedKeys.v34687, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove267), (EN.Certificate.SharedKeys.v34724, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove242), (EN.Certificate.SharedKeys.v34759, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove223), (EN.Certificate.SharedKeys.v30488, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove252), (EN.Certificate.SharedKeys.v34879, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove224), (EN.Certificate.SharedKeys.v35147, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove243), (EN.Certificate.SharedKeys.v35178, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (EN.Certificate.SharedKeys.v34935, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove257), (EN.Certificate.SharedKeys.v34977, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove226), (EN.Certificate.SharedKeys.v35203, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove244), (EN.Certificate.SharedKeys.v35234, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (EN.Certificate.SharedKeys.v35280, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove253), (EN.Certificate.SharedKeys.v35331, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (EN.Certificate.SharedKeys.v35382, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (EN.Certificate.SharedKeys.v35443, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01637 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-708101) 67108864, #[(⟨5, 63, 3, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 3, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 255, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1759, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01652, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove159), (EN.Certificate.SharedKeys.v04193, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove261), (EN.Certificate.SharedKeys.v04431, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove167), (EN.Certificate.SharedKeys.v05786, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove168), (EN.Certificate.SharedKeys.v06948, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove169), (EN.Certificate.SharedKeys.v05791, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove170), (EN.Certificate.SharedKeys.v06955, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove171), (EN.Certificate.SharedKeys.v08519, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove265), (EN.Certificate.SharedKeys.v09450, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove173), (EN.Certificate.SharedKeys.v07347, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove262), (EN.Certificate.SharedKeys.v07971, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove175), (EN.Certificate.SharedKeys.v10152, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove176), (EN.Certificate.SharedKeys.v10846, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove177), (EN.Certificate.SharedKeys.v10159, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove178), (EN.Certificate.SharedKeys.v10853, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove179), (EN.Certificate.SharedKeys.v11415, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove180), (EN.Certificate.SharedKeys.v11744, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove181)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08432
end
