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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayDegreeMaskMoves.Rows08256
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922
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
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P044
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P057
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P005
public import ENReplay.Keys.P012
public import ENReplay.Keys.P022
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923
public import ENReplay.Keys.P037
public import ENReplay.Keys.P039
public import ENReplay.Keys.P045
public import ENReplay.Keys.P058

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows08320

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07064 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (6307755) 67108864, #[(⟨6, 922, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07065, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v18078, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove109), (EN.Certificate.SharedKeys.v24500, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove63), (EN.Certificate.SharedKeys.v24706, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove87), (EN.Certificate.SharedKeys.v25073, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove64), (EN.Certificate.SharedKeys.v19036, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove99), (EN.Certificate.SharedKeys.v26001, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove65), (EN.Certificate.SharedKeys.v26084, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove88), (EN.Certificate.SharedKeys.v28167, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (EN.Certificate.SharedKeys.v27452, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove105), (EN.Certificate.SharedKeys.v27622, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove67), (EN.Certificate.SharedKeys.v28455, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove89), (EN.Certificate.SharedKeys.v28686, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (EN.Certificate.SharedKeys.v32147, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove100), (EN.Certificate.SharedKeys.v32243, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (EN.Certificate.SharedKeys.v32613, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (EN.Certificate.SharedKeys.v32745, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v20003, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove108), (EN.Certificate.SharedKeys.v28081, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove71), (EN.Certificate.SharedKeys.v30404, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove91), (EN.Certificate.SharedKeys.v34736, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (EN.Certificate.SharedKeys.v20813, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove101), (EN.Certificate.SharedKeys.v30310, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (EN.Certificate.SharedKeys.v30501, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove92), (EN.Certificate.SharedKeys.v34900, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v29666, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove106), (EN.Certificate.SharedKeys.v34922, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (EN.Certificate.SharedKeys.v34956, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (EN.Certificate.SharedKeys.v34998, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v33100, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (EN.Certificate.SharedKeys.v35040, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35082, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35133, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00471 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3682535) 33554432, #[(⟨4, 30, 1, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 30, 1, 1, #[0, 0, 0, 2]⟩, -1), (⟨5, 62, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00472, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove0), (EN.Certificate.SharedKeys.v01424, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove1), (EN.Certificate.SharedKeys.v02630, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove2), (EN.Certificate.SharedKeys.v02779, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove3), (EN.Certificate.SharedKeys.v03221, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove132), (EN.Certificate.SharedKeys.v01701, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove5), (EN.Certificate.SharedKeys.v03099, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove6), (EN.Certificate.SharedKeys.v03225, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove7), (EN.Certificate.SharedKeys.v03604, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove8)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00471 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-4408493) 67108864, #[(⟨4, 30, 1, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 30, 1, 1, #[0, 0, 1, 1]⟩, -1), (⟨5, 62, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00475, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove0), (EN.Certificate.SharedKeys.v01282, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove112), (EN.Certificate.SharedKeys.v02555, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove11), (EN.Certificate.SharedKeys.v02626, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove14), (EN.Certificate.SharedKeys.v03090, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove12), (EN.Certificate.SharedKeys.v01701, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove5), (EN.Certificate.SharedKeys.v03099, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove6), (EN.Certificate.SharedKeys.v03225, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove7), (EN.Certificate.SharedKeys.v03604, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove8)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00471 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1049067) 33554432, #[(⟨4, 30, 1, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 30, 1, 1, #[0, 1, 1, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00482, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove133), (EN.Certificate.SharedKeys.v01275, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (EN.Certificate.SharedKeys.v01695, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove134), (EN.Certificate.SharedKeys.v02555, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove11), (EN.Certificate.SharedKeys.v03090, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove12), (EN.Certificate.SharedKeys.v02630, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove2), (EN.Certificate.SharedKeys.v03221, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove132), (EN.Certificate.SharedKeys.v03099, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove6), (EN.Certificate.SharedKeys.v03604, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove8)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00471 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-5251605) 67108864, #[(⟨4, 30, 1, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 30, 1, 1, #[0, 1, 0, 1]⟩, -1), (⟨5, 62, 4, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00480, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove0), (EN.Certificate.SharedKeys.v01412, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove13), (EN.Certificate.SharedKeys.v01695, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove134), (EN.Certificate.SharedKeys.v02626, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove14), (EN.Certificate.SharedKeys.v03090, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove12), (EN.Certificate.SharedKeys.v02779, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove3), (EN.Certificate.SharedKeys.v03221, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove132), (EN.Certificate.SharedKeys.v03225, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove7), (EN.Certificate.SharedKeys.v03604, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove8)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01410 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-24891) 2097152, #[(⟨5, 62, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 126, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 254, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 926, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1751, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01425, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (EN.Certificate.SharedKeys.v04117, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove15), (EN.Certificate.SharedKeys.v04361, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove16), (EN.Certificate.SharedKeys.v05645, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove17), (EN.Certificate.SharedKeys.v06767, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove18), (EN.Certificate.SharedKeys.v05680, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove19), (EN.Certificate.SharedKeys.v06794, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove20), (EN.Certificate.SharedKeys.v08466, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove21), (EN.Certificate.SharedKeys.v09346, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove22), (EN.Certificate.SharedKeys.v07278, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove23), (EN.Certificate.SharedKeys.v07844, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove24), (EN.Certificate.SharedKeys.v10031, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove25), (EN.Certificate.SharedKeys.v10706, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove26), (EN.Certificate.SharedKeys.v10045, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove27), (EN.Certificate.SharedKeys.v10720, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove28), (EN.Certificate.SharedKeys.v11066, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove29), (EN.Certificate.SharedKeys.v11469, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove30)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01410 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-153867) 33554432, #[(⟨5, 62, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 4, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 246, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 254, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01420, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (EN.Certificate.SharedKeys.v04211, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove135), (EN.Certificate.SharedKeys.v04361, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove16), (EN.Certificate.SharedKeys.v06334, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove32), (EN.Certificate.SharedKeys.v06767, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove18), (EN.Certificate.SharedKeys.v06383, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove33), (EN.Certificate.SharedKeys.v06794, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove20), (EN.Certificate.SharedKeys.v09155, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove34), (EN.Certificate.SharedKeys.v09346, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove22), (EN.Certificate.SharedKeys.v07598, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove136), (EN.Certificate.SharedKeys.v07844, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove24), (EN.Certificate.SharedKeys.v10375, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove115), (EN.Certificate.SharedKeys.v10706, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove26), (EN.Certificate.SharedKeys.v10401, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove137), (EN.Certificate.SharedKeys.v10720, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove28), (EN.Certificate.SharedKeys.v11244, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove38), (EN.Certificate.SharedKeys.v11469, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove30)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01410 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (200493) 67108864, #[(⟨5, 62, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 4, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 922, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01411, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (EN.Certificate.SharedKeys.v07075, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove39), (EN.Certificate.SharedKeys.v07278, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove23), (EN.Certificate.SharedKeys.v07598, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove136), (EN.Certificate.SharedKeys.v07844, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove24), (EN.Certificate.SharedKeys.v09763, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove116), (EN.Certificate.SharedKeys.v10031, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove25), (EN.Certificate.SharedKeys.v10375, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove115), (EN.Certificate.SharedKeys.v10706, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove26), (EN.Certificate.SharedKeys.v09794, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove138), (EN.Certificate.SharedKeys.v10045, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove27), (EN.Certificate.SharedKeys.v10401, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove137), (EN.Certificate.SharedKeys.v10720, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove28), (EN.Certificate.SharedKeys.v10959, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove117), (EN.Certificate.SharedKeys.v11066, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove29), (EN.Certificate.SharedKeys.v11244, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove38), (EN.Certificate.SharedKeys.v11469, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove30)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01410 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-560745) 16777216, #[(⟨5, 62, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 693, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01416, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (EN.Certificate.SharedKeys.v05014, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove118), (EN.Certificate.SharedKeys.v05645, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove17), (EN.Certificate.SharedKeys.v06334, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove32), (EN.Certificate.SharedKeys.v06767, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove18), (EN.Certificate.SharedKeys.v07441, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove44), (EN.Certificate.SharedKeys.v08466, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove21), (EN.Certificate.SharedKeys.v09155, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove34), (EN.Certificate.SharedKeys.v09346, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove22), (EN.Certificate.SharedKeys.v09763, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove116), (EN.Certificate.SharedKeys.v10031, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove25), (EN.Certificate.SharedKeys.v10375, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove115), (EN.Certificate.SharedKeys.v10706, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove26), (EN.Certificate.SharedKeys.v10959, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove117), (EN.Certificate.SharedKeys.v11066, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove29), (EN.Certificate.SharedKeys.v11244, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove38), (EN.Certificate.SharedKeys.v11469, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove30)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01410 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (182949) 8388608, #[(⟨5, 62, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 4, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 693, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01413, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (EN.Certificate.SharedKeys.v05063, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove45), (EN.Certificate.SharedKeys.v05680, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove19), (EN.Certificate.SharedKeys.v06383, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove33), (EN.Certificate.SharedKeys.v06794, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove20), (EN.Certificate.SharedKeys.v07441, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove44), (EN.Certificate.SharedKeys.v08466, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove21), (EN.Certificate.SharedKeys.v09155, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove34), (EN.Certificate.SharedKeys.v09346, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove22), (EN.Certificate.SharedKeys.v09794, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove138), (EN.Certificate.SharedKeys.v10045, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove27), (EN.Certificate.SharedKeys.v10401, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove137), (EN.Certificate.SharedKeys.v10720, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove28), (EN.Certificate.SharedKeys.v10959, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove117), (EN.Certificate.SharedKeys.v11066, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove29), (EN.Certificate.SharedKeys.v11244, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove38), (EN.Certificate.SharedKeys.v11469, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove30)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07071 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-308227) 16777216, #[(⟨6, 922, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07077, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v16787, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove47), (EN.Certificate.SharedKeys.v17461, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove48), (EN.Certificate.SharedKeys.v18960, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove49), (EN.Certificate.SharedKeys.v20057, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove50), (EN.Certificate.SharedKeys.v19901, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove139), (EN.Certificate.SharedKeys.v20229, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove52), (EN.Certificate.SharedKeys.v23539, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove53), (EN.Certificate.SharedKeys.v23717, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (EN.Certificate.SharedKeys.v24506, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove55), (EN.Certificate.SharedKeys.v25075, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove56), (EN.Certificate.SharedKeys.v26021, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove57), (EN.Certificate.SharedKeys.v28175, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (EN.Certificate.SharedKeys.v27626, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove140), (EN.Certificate.SharedKeys.v28694, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (EN.Certificate.SharedKeys.v32244, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (EN.Certificate.SharedKeys.v32753, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v24513, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove63), (EN.Certificate.SharedKeys.v25080, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove64), (EN.Certificate.SharedKeys.v26026, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove65), (EN.Certificate.SharedKeys.v28180, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (EN.Certificate.SharedKeys.v27631, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove141), (EN.Certificate.SharedKeys.v28699, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (EN.Certificate.SharedKeys.v32250, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (EN.Certificate.SharedKeys.v32759, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v28090, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove71), (EN.Certificate.SharedKeys.v34746, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (EN.Certificate.SharedKeys.v30320, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (EN.Certificate.SharedKeys.v34901, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v34923, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (EN.Certificate.SharedKeys.v34999, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v35041, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35134, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07071 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3172947) 67108864, #[(⟨6, 922, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07076, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v17014, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove79), (EN.Certificate.SharedKeys.v17461, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove48), (EN.Certificate.SharedKeys.v18977, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove80), (EN.Certificate.SharedKeys.v20057, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove50), (EN.Certificate.SharedKeys.v20109, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove142), (EN.Certificate.SharedKeys.v20229, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove52), (EN.Certificate.SharedKeys.v23655, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove143), (EN.Certificate.SharedKeys.v23717, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (EN.Certificate.SharedKeys.v24675, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove83), (EN.Certificate.SharedKeys.v25075, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove56), (EN.Certificate.SharedKeys.v26085, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove84), (EN.Certificate.SharedKeys.v28175, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (EN.Certificate.SharedKeys.v28463, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove85), (EN.Certificate.SharedKeys.v28694, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (EN.Certificate.SharedKeys.v32621, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (EN.Certificate.SharedKeys.v32753, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v24690, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove87), (EN.Certificate.SharedKeys.v25080, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove64), (EN.Certificate.SharedKeys.v26091, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove88), (EN.Certificate.SharedKeys.v28180, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (EN.Certificate.SharedKeys.v28468, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove89), (EN.Certificate.SharedKeys.v28699, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (EN.Certificate.SharedKeys.v32627, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (EN.Certificate.SharedKeys.v32759, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v30406, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove91), (EN.Certificate.SharedKeys.v34746, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (EN.Certificate.SharedKeys.v30510, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove92), (EN.Certificate.SharedKeys.v34901, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v34957, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (EN.Certificate.SharedKeys.v34999, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v35083, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35134, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07071 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1426133) 33554432, #[(⟨6, 922, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6577, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07075, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v17665, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove95), (EN.Certificate.SharedKeys.v18960, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove49), (EN.Certificate.SharedKeys.v18977, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove80), (EN.Certificate.SharedKeys.v20057, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove50), (EN.Certificate.SharedKeys.v23493, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove96), (EN.Certificate.SharedKeys.v23539, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove53), (EN.Certificate.SharedKeys.v23655, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove143), (EN.Certificate.SharedKeys.v23717, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (EN.Certificate.SharedKeys.v19043, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove97), (EN.Certificate.SharedKeys.v26021, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove57), (EN.Certificate.SharedKeys.v26085, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove84), (EN.Certificate.SharedKeys.v28175, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (EN.Certificate.SharedKeys.v32142, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove119), (EN.Certificate.SharedKeys.v32244, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (EN.Certificate.SharedKeys.v32621, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (EN.Certificate.SharedKeys.v32753, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v19052, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove99), (EN.Certificate.SharedKeys.v26026, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove65), (EN.Certificate.SharedKeys.v26091, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove88), (EN.Certificate.SharedKeys.v28180, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (EN.Certificate.SharedKeys.v32148, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove100), (EN.Certificate.SharedKeys.v32250, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (EN.Certificate.SharedKeys.v32627, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (EN.Certificate.SharedKeys.v32759, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v20821, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove101), (EN.Certificate.SharedKeys.v30320, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (EN.Certificate.SharedKeys.v30510, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove92), (EN.Certificate.SharedKeys.v34901, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v33103, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (EN.Certificate.SharedKeys.v35041, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35083, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35134, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07071 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-31073) 16777216, #[(⟨6, 922, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7088, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07074, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v18936, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove103), (EN.Certificate.SharedKeys.v19901, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove139), (EN.Certificate.SharedKeys.v20109, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove142), (EN.Certificate.SharedKeys.v20229, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove52), (EN.Certificate.SharedKeys.v23493, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove96), (EN.Certificate.SharedKeys.v23539, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove53), (EN.Certificate.SharedKeys.v23655, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove143), (EN.Certificate.SharedKeys.v23717, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (EN.Certificate.SharedKeys.v27449, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove120), (EN.Certificate.SharedKeys.v27626, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove140), (EN.Certificate.SharedKeys.v28463, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove85), (EN.Certificate.SharedKeys.v28694, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (EN.Certificate.SharedKeys.v32142, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove119), (EN.Certificate.SharedKeys.v32244, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (EN.Certificate.SharedKeys.v32621, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (EN.Certificate.SharedKeys.v32753, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v27464, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove105), (EN.Certificate.SharedKeys.v27631, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove141), (EN.Certificate.SharedKeys.v28468, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove89), (EN.Certificate.SharedKeys.v28699, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (EN.Certificate.SharedKeys.v32148, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove100), (EN.Certificate.SharedKeys.v32250, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (EN.Certificate.SharedKeys.v32627, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (EN.Certificate.SharedKeys.v32759, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v29669, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove144), (EN.Certificate.SharedKeys.v34923, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (EN.Certificate.SharedKeys.v34957, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (EN.Certificate.SharedKeys.v34999, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v33103, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (EN.Certificate.SharedKeys.v35041, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35083, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35134, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07071 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1276945) 8388608, #[(⟨6, 922, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6828, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07073, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v18062, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove107), (EN.Certificate.SharedKeys.v24506, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove55), (EN.Certificate.SharedKeys.v24675, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove83), (EN.Certificate.SharedKeys.v25075, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove56), (EN.Certificate.SharedKeys.v19043, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove97), (EN.Certificate.SharedKeys.v26021, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove57), (EN.Certificate.SharedKeys.v26085, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove84), (EN.Certificate.SharedKeys.v28175, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (EN.Certificate.SharedKeys.v27449, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove120), (EN.Certificate.SharedKeys.v27626, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove140), (EN.Certificate.SharedKeys.v28463, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove85), (EN.Certificate.SharedKeys.v28694, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (EN.Certificate.SharedKeys.v32142, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove119), (EN.Certificate.SharedKeys.v32244, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (EN.Certificate.SharedKeys.v32621, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (EN.Certificate.SharedKeys.v32753, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v20004, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove108), (EN.Certificate.SharedKeys.v28090, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove71), (EN.Certificate.SharedKeys.v30406, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove91), (EN.Certificate.SharedKeys.v34746, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (EN.Certificate.SharedKeys.v20821, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove101), (EN.Certificate.SharedKeys.v30320, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (EN.Certificate.SharedKeys.v30510, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove92), (EN.Certificate.SharedKeys.v34901, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v29669, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove144), (EN.Certificate.SharedKeys.v34923, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (EN.Certificate.SharedKeys.v34957, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (EN.Certificate.SharedKeys.v34999, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v33103, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (EN.Certificate.SharedKeys.v35041, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35083, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35134, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07071 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (1225263) 16777216, #[(⟨6, 922, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07072, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v18082, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove109), (EN.Certificate.SharedKeys.v24513, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove63), (EN.Certificate.SharedKeys.v24690, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove87), (EN.Certificate.SharedKeys.v25080, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove64), (EN.Certificate.SharedKeys.v19052, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove99), (EN.Certificate.SharedKeys.v26026, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove65), (EN.Certificate.SharedKeys.v26091, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove88), (EN.Certificate.SharedKeys.v28180, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (EN.Certificate.SharedKeys.v27464, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove105), (EN.Certificate.SharedKeys.v27631, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove141), (EN.Certificate.SharedKeys.v28468, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove89), (EN.Certificate.SharedKeys.v28699, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (EN.Certificate.SharedKeys.v32148, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove100), (EN.Certificate.SharedKeys.v32250, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (EN.Certificate.SharedKeys.v32627, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (EN.Certificate.SharedKeys.v32759, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v20004, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove108), (EN.Certificate.SharedKeys.v28090, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove71), (EN.Certificate.SharedKeys.v30406, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove91), (EN.Certificate.SharedKeys.v34746, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (EN.Certificate.SharedKeys.v20821, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove101), (EN.Certificate.SharedKeys.v30320, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (EN.Certificate.SharedKeys.v30510, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove92), (EN.Certificate.SharedKeys.v34901, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v29669, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove144), (EN.Certificate.SharedKeys.v34923, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (EN.Certificate.SharedKeys.v34957, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (EN.Certificate.SharedKeys.v34999, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v33103, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (EN.Certificate.SharedKeys.v35041, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35083, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35134, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows08320
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08336

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00495 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-4540003) 33554432, #[(⟨4, 30, 1, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[0, 2, 0, 0]⟩, -1), (⟨5, 62, 4, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 254, 1, 3, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 254, 3, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00499, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove0), (EN.Certificate.SharedKeys.v01441, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove13), (EN.Certificate.SharedKeys.v01717, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove10), (EN.Certificate.SharedKeys.v02706, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove14), (EN.Certificate.SharedKeys.v03136, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove12), (EN.Certificate.SharedKeys.v02706, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove110), (EN.Certificate.SharedKeys.v03136, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove4), (EN.Certificate.SharedKeys.v03237, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove145), (EN.Certificate.SharedKeys.v03620, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00495 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-13153723) 67108864, #[(⟨4, 30, 1, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[1, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 1, 0, 0]⟩, -2), (⟨5, 254, 1, 3, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 254, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00506, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove0), (EN.Certificate.SharedKeys.v01300, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (EN.Certificate.SharedKeys.v01717, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove10), (EN.Certificate.SharedKeys.v02571, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove11), (EN.Certificate.SharedKeys.v03136, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove12), (EN.Certificate.SharedKeys.v02571, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove2), (EN.Certificate.SharedKeys.v03136, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove4), (EN.Certificate.SharedKeys.v03148, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove6), (EN.Certificate.SharedKeys.v03620, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove8)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00495 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-5142437) 67108864, #[(⟨4, 30, 1, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[0, 1, 0, 1]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00496, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove111), (EN.Certificate.SharedKeys.v01333, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove112), (EN.Certificate.SharedKeys.v02571, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove11), (EN.Certificate.SharedKeys.v02706, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove14), (EN.Certificate.SharedKeys.v03136, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove12), (EN.Certificate.SharedKeys.v01727, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove146), (EN.Certificate.SharedKeys.v03148, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove6), (EN.Certificate.SharedKeys.v03237, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove145), (EN.Certificate.SharedKeys.v03620, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove8)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-5142437) 67108864, #[(⟨4, 30, 1, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[0, 1, 0, 1]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01431 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1420645) 67108864, #[(⟨5, 62, 4, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 4, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 126, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 254, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 926, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 766, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1885, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1751, 7, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01442, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (EN.Certificate.SharedKeys.v04123, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove15), (EN.Certificate.SharedKeys.v04367, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove16), (EN.Certificate.SharedKeys.v05659, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove17), (EN.Certificate.SharedKeys.v06780, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove18), (EN.Certificate.SharedKeys.v05659, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove19), (EN.Certificate.SharedKeys.v06780, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove20), (EN.Certificate.SharedKeys.v08473, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove21), (EN.Certificate.SharedKeys.v09353, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove22), (EN.Certificate.SharedKeys.v07283, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove23), (EN.Certificate.SharedKeys.v07850, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove24), (EN.Certificate.SharedKeys.v10038, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove25), (EN.Certificate.SharedKeys.v10713, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove26), (EN.Certificate.SharedKeys.v10038, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove27), (EN.Certificate.SharedKeys.v10713, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove28), (EN.Certificate.SharedKeys.v11072, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove29), (EN.Certificate.SharedKeys.v11476, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove30)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01431 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2124613) 67108864, #[(⟨5, 62, 4, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 4, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 246, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 254, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 766, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1916, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1788, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01438, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (EN.Certificate.SharedKeys.v04218, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove135), (EN.Certificate.SharedKeys.v04367, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove16), (EN.Certificate.SharedKeys.v06348, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove32), (EN.Certificate.SharedKeys.v06780, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove18), (EN.Certificate.SharedKeys.v06348, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove33), (EN.Certificate.SharedKeys.v06780, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove20), (EN.Certificate.SharedKeys.v09162, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove34), (EN.Certificate.SharedKeys.v09353, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove22), (EN.Certificate.SharedKeys.v07604, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove136), (EN.Certificate.SharedKeys.v07850, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove24), (EN.Certificate.SharedKeys.v10382, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove115), (EN.Certificate.SharedKeys.v10713, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove26), (EN.Certificate.SharedKeys.v10382, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove137), (EN.Certificate.SharedKeys.v10713, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove28), (EN.Certificate.SharedKeys.v11251, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove38), (EN.Certificate.SharedKeys.v11476, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove30)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01431 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-4553003) 67108864, #[(⟨5, 62, 4, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 4, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 922, 7, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1885, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1916, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 2012, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01432, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (EN.Certificate.SharedKeys.v07081, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove39), (EN.Certificate.SharedKeys.v07283, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove23), (EN.Certificate.SharedKeys.v07604, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove136), (EN.Certificate.SharedKeys.v07850, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove24), (EN.Certificate.SharedKeys.v09790, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove116), (EN.Certificate.SharedKeys.v10038, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove25), (EN.Certificate.SharedKeys.v10382, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove115), (EN.Certificate.SharedKeys.v10713, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove26), (EN.Certificate.SharedKeys.v09790, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove147), (EN.Certificate.SharedKeys.v10038, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove27), (EN.Certificate.SharedKeys.v10382, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove137), (EN.Certificate.SharedKeys.v10713, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove28), (EN.Certificate.SharedKeys.v10965, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove117), (EN.Certificate.SharedKeys.v11072, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove29), (EN.Certificate.SharedKeys.v11251, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove38), (EN.Certificate.SharedKeys.v11476, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove30)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01431 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (74287) 8388608, #[(⟨5, 62, 4, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 4, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 693, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 7, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01434, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove113), (EN.Certificate.SharedKeys.v05039, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove118), (EN.Certificate.SharedKeys.v05659, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove17), (EN.Certificate.SharedKeys.v06348, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove32), (EN.Certificate.SharedKeys.v06780, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove18), (EN.Certificate.SharedKeys.v07454, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove44), (EN.Certificate.SharedKeys.v08473, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove21), (EN.Certificate.SharedKeys.v09162, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove34), (EN.Certificate.SharedKeys.v09353, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove22), (EN.Certificate.SharedKeys.v09790, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove116), (EN.Certificate.SharedKeys.v10038, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove25), (EN.Certificate.SharedKeys.v10382, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove115), (EN.Certificate.SharedKeys.v10713, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove26), (EN.Certificate.SharedKeys.v10965, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove117), (EN.Certificate.SharedKeys.v11072, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove29), (EN.Certificate.SharedKeys.v11251, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove38), (EN.Certificate.SharedKeys.v11476, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove30)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (74287) 8388608, #[(⟨5, 62, 4, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 4, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 693, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 7, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07078 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1189399) 33554432, #[(⟨6, 922, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42414, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43889, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44462, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44348, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44476, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44460, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07083, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v16788, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove47), (EN.Certificate.SharedKeys.v17462, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove48), (EN.Certificate.SharedKeys.v18961, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove49), (EN.Certificate.SharedKeys.v20058, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove50), (EN.Certificate.SharedKeys.v19902, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove139), (EN.Certificate.SharedKeys.v20230, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove52), (EN.Certificate.SharedKeys.v23540, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove53), (EN.Certificate.SharedKeys.v23718, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (EN.Certificate.SharedKeys.v24508, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove55), (EN.Certificate.SharedKeys.v25077, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove56), (EN.Certificate.SharedKeys.v26023, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove57), (EN.Certificate.SharedKeys.v28176, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (EN.Certificate.SharedKeys.v27627, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove140), (EN.Certificate.SharedKeys.v28695, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (EN.Certificate.SharedKeys.v32245, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (EN.Certificate.SharedKeys.v32754, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v24508, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove63), (EN.Certificate.SharedKeys.v25077, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove64), (EN.Certificate.SharedKeys.v26023, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove65), (EN.Certificate.SharedKeys.v28176, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (EN.Certificate.SharedKeys.v27627, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove141), (EN.Certificate.SharedKeys.v28695, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (EN.Certificate.SharedKeys.v32245, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (EN.Certificate.SharedKeys.v32754, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v28091, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove71), (EN.Certificate.SharedKeys.v34747, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (EN.Certificate.SharedKeys.v30321, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (EN.Certificate.SharedKeys.v34902, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v34924, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (EN.Certificate.SharedKeys.v35000, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v35042, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35135, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07078 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-5582437) 33554432, #[(⟨6, 922, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42414, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43892, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44462, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44476, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48756, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48048, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07082, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v17015, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove79), (EN.Certificate.SharedKeys.v17462, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove48), (EN.Certificate.SharedKeys.v18978, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove80), (EN.Certificate.SharedKeys.v20058, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove50), (EN.Certificate.SharedKeys.v20110, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove142), (EN.Certificate.SharedKeys.v20230, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove52), (EN.Certificate.SharedKeys.v23656, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove143), (EN.Certificate.SharedKeys.v23718, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (EN.Certificate.SharedKeys.v24677, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove83), (EN.Certificate.SharedKeys.v25077, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove56), (EN.Certificate.SharedKeys.v26086, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove84), (EN.Certificate.SharedKeys.v28176, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (EN.Certificate.SharedKeys.v28464, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove85), (EN.Certificate.SharedKeys.v28695, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (EN.Certificate.SharedKeys.v32622, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (EN.Certificate.SharedKeys.v32754, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v24677, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove87), (EN.Certificate.SharedKeys.v25077, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove64), (EN.Certificate.SharedKeys.v26086, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove88), (EN.Certificate.SharedKeys.v28176, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (EN.Certificate.SharedKeys.v28464, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove89), (EN.Certificate.SharedKeys.v28695, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (EN.Certificate.SharedKeys.v32622, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (EN.Certificate.SharedKeys.v32754, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v30409, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove91), (EN.Certificate.SharedKeys.v34747, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (EN.Certificate.SharedKeys.v30512, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove92), (EN.Certificate.SharedKeys.v34902, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v34958, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (EN.Certificate.SharedKeys.v35000, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v35084, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35135, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07078 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1946443) 16777216, #[(⟨6, 922, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 7, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6577, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43889, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43892, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44462, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48692, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48756, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15276, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07081, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v17666, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove95), (EN.Certificate.SharedKeys.v18961, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove49), (EN.Certificate.SharedKeys.v18978, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove80), (EN.Certificate.SharedKeys.v20058, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove50), (EN.Certificate.SharedKeys.v23494, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove96), (EN.Certificate.SharedKeys.v23540, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove53), (EN.Certificate.SharedKeys.v23656, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove143), (EN.Certificate.SharedKeys.v23718, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (EN.Certificate.SharedKeys.v19046, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove97), (EN.Certificate.SharedKeys.v26023, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove57), (EN.Certificate.SharedKeys.v26086, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove84), (EN.Certificate.SharedKeys.v28176, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (EN.Certificate.SharedKeys.v32144, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove119), (EN.Certificate.SharedKeys.v32245, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (EN.Certificate.SharedKeys.v32622, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (EN.Certificate.SharedKeys.v32754, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v19046, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove99), (EN.Certificate.SharedKeys.v26023, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove65), (EN.Certificate.SharedKeys.v26086, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove88), (EN.Certificate.SharedKeys.v28176, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (EN.Certificate.SharedKeys.v32144, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove148), (EN.Certificate.SharedKeys.v32245, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (EN.Certificate.SharedKeys.v32622, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (EN.Certificate.SharedKeys.v32754, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v20822, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove101), (EN.Certificate.SharedKeys.v30321, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (EN.Certificate.SharedKeys.v30512, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove92), (EN.Certificate.SharedKeys.v34902, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v33104, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (EN.Certificate.SharedKeys.v35042, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35084, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35135, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07078 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (4974167) 67108864, #[(⟨6, 922, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7088, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44348, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44476, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48692, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48756, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44856, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07080, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v18937, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove103), (EN.Certificate.SharedKeys.v19902, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove139), (EN.Certificate.SharedKeys.v20110, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove142), (EN.Certificate.SharedKeys.v20230, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove52), (EN.Certificate.SharedKeys.v23494, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove96), (EN.Certificate.SharedKeys.v23540, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove53), (EN.Certificate.SharedKeys.v23656, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove143), (EN.Certificate.SharedKeys.v23718, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (EN.Certificate.SharedKeys.v27454, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove120), (EN.Certificate.SharedKeys.v27627, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove140), (EN.Certificate.SharedKeys.v28464, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove85), (EN.Certificate.SharedKeys.v28695, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (EN.Certificate.SharedKeys.v32144, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove119), (EN.Certificate.SharedKeys.v32245, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (EN.Certificate.SharedKeys.v32622, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (EN.Certificate.SharedKeys.v32754, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v27454, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove149), (EN.Certificate.SharedKeys.v27627, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove141), (EN.Certificate.SharedKeys.v28464, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove89), (EN.Certificate.SharedKeys.v28695, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (EN.Certificate.SharedKeys.v32144, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove148), (EN.Certificate.SharedKeys.v32245, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (EN.Certificate.SharedKeys.v32622, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (EN.Certificate.SharedKeys.v32754, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v29670, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove144), (EN.Certificate.SharedKeys.v34924, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (EN.Certificate.SharedKeys.v34958, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (EN.Certificate.SharedKeys.v35000, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v33104, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (EN.Certificate.SharedKeys.v35042, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35084, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35135, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07078 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-50185) 4194304, #[(⟨6, 922, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07079, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove114), (EN.Certificate.SharedKeys.v18067, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove107), (EN.Certificate.SharedKeys.v24508, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove55), (EN.Certificate.SharedKeys.v24677, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove83), (EN.Certificate.SharedKeys.v25077, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove56), (EN.Certificate.SharedKeys.v19046, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove97), (EN.Certificate.SharedKeys.v26023, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove57), (EN.Certificate.SharedKeys.v26086, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove84), (EN.Certificate.SharedKeys.v28176, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (EN.Certificate.SharedKeys.v27454, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove120), (EN.Certificate.SharedKeys.v27627, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove140), (EN.Certificate.SharedKeys.v28464, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove85), (EN.Certificate.SharedKeys.v28695, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (EN.Certificate.SharedKeys.v32144, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove119), (EN.Certificate.SharedKeys.v32245, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (EN.Certificate.SharedKeys.v32622, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (EN.Certificate.SharedKeys.v32754, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v20006, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove108), (EN.Certificate.SharedKeys.v28091, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove71), (EN.Certificate.SharedKeys.v30409, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove91), (EN.Certificate.SharedKeys.v34747, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (EN.Certificate.SharedKeys.v20822, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove101), (EN.Certificate.SharedKeys.v30321, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (EN.Certificate.SharedKeys.v30512, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove92), (EN.Certificate.SharedKeys.v34902, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v29670, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove144), (EN.Certificate.SharedKeys.v34924, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (EN.Certificate.SharedKeys.v34958, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (EN.Certificate.SharedKeys.v35000, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v33104, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (EN.Certificate.SharedKeys.v35042, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35084, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35135, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-50185) 4194304, #[(⟨6, 922, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07084 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-7211361) 33554432, #[(⟨6, 922, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07090, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v16789, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove47), (EN.Certificate.SharedKeys.v17463, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove48), (EN.Certificate.SharedKeys.v18952, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove49), (EN.Certificate.SharedKeys.v20060, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove50), (EN.Certificate.SharedKeys.v19903, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove139), (EN.Certificate.SharedKeys.v20232, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove52), (EN.Certificate.SharedKeys.v23542, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove53), (EN.Certificate.SharedKeys.v23721, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (EN.Certificate.SharedKeys.v24509, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove55), (EN.Certificate.SharedKeys.v25078, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove56), (EN.Certificate.SharedKeys.v26003, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove57), (EN.Certificate.SharedKeys.v28178, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (EN.Certificate.SharedKeys.v27629, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove140), (EN.Certificate.SharedKeys.v28697, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (EN.Certificate.SharedKeys.v32249, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (EN.Certificate.SharedKeys.v32758, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v24514, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove63), (EN.Certificate.SharedKeys.v25081, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove64), (EN.Certificate.SharedKeys.v26005, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove65), (EN.Certificate.SharedKeys.v28182, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (EN.Certificate.SharedKeys.v27632, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove141), (EN.Certificate.SharedKeys.v28701, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (EN.Certificate.SharedKeys.v32254, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (EN.Certificate.SharedKeys.v32763, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v28093, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove71), (EN.Certificate.SharedKeys.v34748, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (EN.Certificate.SharedKeys.v30311, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (EN.Certificate.SharedKeys.v34903, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v34925, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (EN.Certificate.SharedKeys.v35001, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v35043, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35136, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows08336
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08352

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07084 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-10267545) 67108864, #[(⟨6, 922, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07089, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v17020, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove79), (EN.Certificate.SharedKeys.v17463, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove48), (EN.Certificate.SharedKeys.v18974, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove80), (EN.Certificate.SharedKeys.v20060, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove50), (EN.Certificate.SharedKeys.v20113, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove142), (EN.Certificate.SharedKeys.v20232, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove52), (EN.Certificate.SharedKeys.v23660, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove143), (EN.Certificate.SharedKeys.v23721, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (EN.Certificate.SharedKeys.v24681, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove83), (EN.Certificate.SharedKeys.v25078, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove56), (EN.Certificate.SharedKeys.v26079, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove84), (EN.Certificate.SharedKeys.v28178, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (EN.Certificate.SharedKeys.v28466, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove85), (EN.Certificate.SharedKeys.v28697, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (EN.Certificate.SharedKeys.v32626, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (EN.Certificate.SharedKeys.v32758, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v24694, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove87), (EN.Certificate.SharedKeys.v25081, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove64), (EN.Certificate.SharedKeys.v26080, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove88), (EN.Certificate.SharedKeys.v28182, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (EN.Certificate.SharedKeys.v28470, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove89), (EN.Certificate.SharedKeys.v28701, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (EN.Certificate.SharedKeys.v32631, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (EN.Certificate.SharedKeys.v32763, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v30403, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove91), (EN.Certificate.SharedKeys.v34748, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (EN.Certificate.SharedKeys.v30500, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove92), (EN.Certificate.SharedKeys.v34903, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v34959, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (EN.Certificate.SharedKeys.v35001, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v35085, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35136, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07084 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (8953273) 33554432, #[(⟨6, 922, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6577, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07088, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v17660, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove95), (EN.Certificate.SharedKeys.v18952, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove49), (EN.Certificate.SharedKeys.v18974, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove80), (EN.Certificate.SharedKeys.v20060, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove50), (EN.Certificate.SharedKeys.v23495, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove96), (EN.Certificate.SharedKeys.v23542, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove53), (EN.Certificate.SharedKeys.v23660, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove143), (EN.Certificate.SharedKeys.v23721, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (EN.Certificate.SharedKeys.v19034, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove97), (EN.Certificate.SharedKeys.v26003, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove57), (EN.Certificate.SharedKeys.v26079, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove84), (EN.Certificate.SharedKeys.v28178, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (EN.Certificate.SharedKeys.v32146, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove119), (EN.Certificate.SharedKeys.v32249, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (EN.Certificate.SharedKeys.v32626, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (EN.Certificate.SharedKeys.v32758, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v19037, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove99), (EN.Certificate.SharedKeys.v26005, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove65), (EN.Certificate.SharedKeys.v26080, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove88), (EN.Certificate.SharedKeys.v28182, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (EN.Certificate.SharedKeys.v32150, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove148), (EN.Certificate.SharedKeys.v32254, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (EN.Certificate.SharedKeys.v32631, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (EN.Certificate.SharedKeys.v32763, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v20814, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove101), (EN.Certificate.SharedKeys.v30311, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (EN.Certificate.SharedKeys.v30500, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove92), (EN.Certificate.SharedKeys.v34903, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v33106, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (EN.Certificate.SharedKeys.v35043, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35085, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35136, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07084 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-3420167) 33554432, #[(⟨6, 922, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7088, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07087, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v18924, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove103), (EN.Certificate.SharedKeys.v19903, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove139), (EN.Certificate.SharedKeys.v20113, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove142), (EN.Certificate.SharedKeys.v20232, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove52), (EN.Certificate.SharedKeys.v23495, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove96), (EN.Certificate.SharedKeys.v23542, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove53), (EN.Certificate.SharedKeys.v23660, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove143), (EN.Certificate.SharedKeys.v23721, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (EN.Certificate.SharedKeys.v27451, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove120), (EN.Certificate.SharedKeys.v27629, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove140), (EN.Certificate.SharedKeys.v28466, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove85), (EN.Certificate.SharedKeys.v28697, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (EN.Certificate.SharedKeys.v32146, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove119), (EN.Certificate.SharedKeys.v32249, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (EN.Certificate.SharedKeys.v32626, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (EN.Certificate.SharedKeys.v32758, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v27463, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove149), (EN.Certificate.SharedKeys.v27632, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove141), (EN.Certificate.SharedKeys.v28470, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove89), (EN.Certificate.SharedKeys.v28701, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (EN.Certificate.SharedKeys.v32150, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove148), (EN.Certificate.SharedKeys.v32254, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (EN.Certificate.SharedKeys.v32631, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (EN.Certificate.SharedKeys.v32763, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v29671, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove144), (EN.Certificate.SharedKeys.v34925, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (EN.Certificate.SharedKeys.v34959, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (EN.Certificate.SharedKeys.v35001, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v33106, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (EN.Certificate.SharedKeys.v35043, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35085, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35136, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07084 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (7117345) 67108864, #[(⟨6, 922, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6828, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07086, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v18065, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove107), (EN.Certificate.SharedKeys.v24509, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove55), (EN.Certificate.SharedKeys.v24681, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove83), (EN.Certificate.SharedKeys.v25078, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove56), (EN.Certificate.SharedKeys.v19034, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove97), (EN.Certificate.SharedKeys.v26003, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove57), (EN.Certificate.SharedKeys.v26079, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove84), (EN.Certificate.SharedKeys.v28178, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (EN.Certificate.SharedKeys.v27451, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove120), (EN.Certificate.SharedKeys.v27629, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove140), (EN.Certificate.SharedKeys.v28466, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove85), (EN.Certificate.SharedKeys.v28697, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (EN.Certificate.SharedKeys.v32146, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove119), (EN.Certificate.SharedKeys.v32249, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (EN.Certificate.SharedKeys.v32626, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (EN.Certificate.SharedKeys.v32758, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v20009, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove108), (EN.Certificate.SharedKeys.v28093, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove71), (EN.Certificate.SharedKeys.v30403, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove91), (EN.Certificate.SharedKeys.v34748, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (EN.Certificate.SharedKeys.v20814, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove101), (EN.Certificate.SharedKeys.v30311, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (EN.Certificate.SharedKeys.v30500, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove92), (EN.Certificate.SharedKeys.v34903, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v29671, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove144), (EN.Certificate.SharedKeys.v34925, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (EN.Certificate.SharedKeys.v34959, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (EN.Certificate.SharedKeys.v35001, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v33106, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (EN.Certificate.SharedKeys.v35043, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35085, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35136, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07084 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (7312361) 33554432, #[(⟨6, 922, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07085, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v18079, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove109), (EN.Certificate.SharedKeys.v24514, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove63), (EN.Certificate.SharedKeys.v24694, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove87), (EN.Certificate.SharedKeys.v25081, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove64), (EN.Certificate.SharedKeys.v19037, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove99), (EN.Certificate.SharedKeys.v26005, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove65), (EN.Certificate.SharedKeys.v26080, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove88), (EN.Certificate.SharedKeys.v28182, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (EN.Certificate.SharedKeys.v27463, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove149), (EN.Certificate.SharedKeys.v27632, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove141), (EN.Certificate.SharedKeys.v28470, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove89), (EN.Certificate.SharedKeys.v28701, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (EN.Certificate.SharedKeys.v32150, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove148), (EN.Certificate.SharedKeys.v32254, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (EN.Certificate.SharedKeys.v32631, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (EN.Certificate.SharedKeys.v32763, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v20009, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove108), (EN.Certificate.SharedKeys.v28093, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove71), (EN.Certificate.SharedKeys.v30403, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove91), (EN.Certificate.SharedKeys.v34748, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (EN.Certificate.SharedKeys.v20814, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove101), (EN.Certificate.SharedKeys.v30311, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (EN.Certificate.SharedKeys.v30500, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove92), (EN.Certificate.SharedKeys.v34903, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v29671, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove144), (EN.Certificate.SharedKeys.v34925, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (EN.Certificate.SharedKeys.v34959, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (EN.Certificate.SharedKeys.v35001, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v33106, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (EN.Certificate.SharedKeys.v35043, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35085, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35136, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07091 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1639579) 33554432, #[(⟨6, 922, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42414, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43889, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44462, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44348, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44476, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44460, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07096, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v16790, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove47), (EN.Certificate.SharedKeys.v17464, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove48), (EN.Certificate.SharedKeys.v18949, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove49), (EN.Certificate.SharedKeys.v20063, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove50), (EN.Certificate.SharedKeys.v19901, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove51), (EN.Certificate.SharedKeys.v20235, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove52), (EN.Certificate.SharedKeys.v23545, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove53), (EN.Certificate.SharedKeys.v23727, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (EN.Certificate.SharedKeys.v24515, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove55), (EN.Certificate.SharedKeys.v25083, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove56), (EN.Certificate.SharedKeys.v25999, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove57), (EN.Certificate.SharedKeys.v28187, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (EN.Certificate.SharedKeys.v27631, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove59), (EN.Certificate.SharedKeys.v28706, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (EN.Certificate.SharedKeys.v32264, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (EN.Certificate.SharedKeys.v32773, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v24515, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove63), (EN.Certificate.SharedKeys.v25083, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove64), (EN.Certificate.SharedKeys.v25999, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove65), (EN.Certificate.SharedKeys.v28187, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (EN.Certificate.SharedKeys.v27631, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove67), (EN.Certificate.SharedKeys.v28706, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (EN.Certificate.SharedKeys.v32264, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (EN.Certificate.SharedKeys.v32773, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v28098, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove71), (EN.Certificate.SharedKeys.v34749, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (EN.Certificate.SharedKeys.v30309, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (EN.Certificate.SharedKeys.v34904, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v34926, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (EN.Certificate.SharedKeys.v35002, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v35044, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35137, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07091 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-7157071) 67108864, #[(⟨6, 922, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42414, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44462, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44476, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48756, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48048, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07095, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v17031, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove79), (EN.Certificate.SharedKeys.v17464, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove48), (EN.Certificate.SharedKeys.v18973, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove80), (EN.Certificate.SharedKeys.v20063, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove50), (EN.Certificate.SharedKeys.v20115, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove142), (EN.Certificate.SharedKeys.v20235, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove52), (EN.Certificate.SharedKeys.v23664, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove143), (EN.Certificate.SharedKeys.v23727, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (EN.Certificate.SharedKeys.v24708, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove83), (EN.Certificate.SharedKeys.v25083, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove56), (EN.Certificate.SharedKeys.v26078, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove84), (EN.Certificate.SharedKeys.v28187, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (EN.Certificate.SharedKeys.v28475, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove85), (EN.Certificate.SharedKeys.v28706, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (EN.Certificate.SharedKeys.v32641, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (EN.Certificate.SharedKeys.v32773, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v24708, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove87), (EN.Certificate.SharedKeys.v25083, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove64), (EN.Certificate.SharedKeys.v26078, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove88), (EN.Certificate.SharedKeys.v28187, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (EN.Certificate.SharedKeys.v28475, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove89), (EN.Certificate.SharedKeys.v28706, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (EN.Certificate.SharedKeys.v32641, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (EN.Certificate.SharedKeys.v32773, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v30402, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove91), (EN.Certificate.SharedKeys.v34749, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (EN.Certificate.SharedKeys.v30498, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove92), (EN.Certificate.SharedKeys.v34904, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v34960, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (EN.Certificate.SharedKeys.v35002, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v35086, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35137, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07091 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (1143621) 67108864, #[(⟨6, 922, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6577, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43889, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44462, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48692, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48756, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15276, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07094, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v17657, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove95), (EN.Certificate.SharedKeys.v18949, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove49), (EN.Certificate.SharedKeys.v18973, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove80), (EN.Certificate.SharedKeys.v20063, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove50), (EN.Certificate.SharedKeys.v23497, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove96), (EN.Certificate.SharedKeys.v23545, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove53), (EN.Certificate.SharedKeys.v23664, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove143), (EN.Certificate.SharedKeys.v23727, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (EN.Certificate.SharedKeys.v19032, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove97), (EN.Certificate.SharedKeys.v25999, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove57), (EN.Certificate.SharedKeys.v26078, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove84), (EN.Certificate.SharedKeys.v28187, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (EN.Certificate.SharedKeys.v32153, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove119), (EN.Certificate.SharedKeys.v32264, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (EN.Certificate.SharedKeys.v32641, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (EN.Certificate.SharedKeys.v32773, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v19032, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove99), (EN.Certificate.SharedKeys.v25999, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove65), (EN.Certificate.SharedKeys.v26078, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove88), (EN.Certificate.SharedKeys.v28187, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (EN.Certificate.SharedKeys.v32153, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove148), (EN.Certificate.SharedKeys.v32264, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (EN.Certificate.SharedKeys.v32641, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (EN.Certificate.SharedKeys.v32773, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v20812, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove101), (EN.Certificate.SharedKeys.v30309, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (EN.Certificate.SharedKeys.v30498, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove92), (EN.Certificate.SharedKeys.v34904, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v33113, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (EN.Certificate.SharedKeys.v35044, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35086, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35137, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07091 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (393443) 4194304, #[(⟨6, 922, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7088, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44348, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44476, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48692, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48756, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44856, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07093, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v18920, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove103), (EN.Certificate.SharedKeys.v19901, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove51), (EN.Certificate.SharedKeys.v20115, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove142), (EN.Certificate.SharedKeys.v20235, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove52), (EN.Certificate.SharedKeys.v23497, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove96), (EN.Certificate.SharedKeys.v23545, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove53), (EN.Certificate.SharedKeys.v23664, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove143), (EN.Certificate.SharedKeys.v23727, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (EN.Certificate.SharedKeys.v27461, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove120), (EN.Certificate.SharedKeys.v27631, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove59), (EN.Certificate.SharedKeys.v28475, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove85), (EN.Certificate.SharedKeys.v28706, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (EN.Certificate.SharedKeys.v32153, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove119), (EN.Certificate.SharedKeys.v32264, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (EN.Certificate.SharedKeys.v32641, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (EN.Certificate.SharedKeys.v32773, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v27461, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove149), (EN.Certificate.SharedKeys.v27631, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove67), (EN.Certificate.SharedKeys.v28475, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove89), (EN.Certificate.SharedKeys.v28706, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (EN.Certificate.SharedKeys.v32153, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove148), (EN.Certificate.SharedKeys.v32264, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (EN.Certificate.SharedKeys.v32641, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (EN.Certificate.SharedKeys.v32773, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v29673, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove144), (EN.Certificate.SharedKeys.v34926, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (EN.Certificate.SharedKeys.v34960, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (EN.Certificate.SharedKeys.v35002, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v33113, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (EN.Certificate.SharedKeys.v35044, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35086, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35137, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07091 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-449899) 8388608, #[(⟨6, 922, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07092, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove114), (EN.Certificate.SharedKeys.v18077, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove107), (EN.Certificate.SharedKeys.v24515, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove55), (EN.Certificate.SharedKeys.v24708, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove83), (EN.Certificate.SharedKeys.v25083, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove56), (EN.Certificate.SharedKeys.v19032, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove97), (EN.Certificate.SharedKeys.v25999, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove57), (EN.Certificate.SharedKeys.v26078, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove84), (EN.Certificate.SharedKeys.v28187, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (EN.Certificate.SharedKeys.v27461, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove120), (EN.Certificate.SharedKeys.v27631, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove59), (EN.Certificate.SharedKeys.v28475, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove85), (EN.Certificate.SharedKeys.v28706, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (EN.Certificate.SharedKeys.v32153, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove119), (EN.Certificate.SharedKeys.v32264, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (EN.Certificate.SharedKeys.v32641, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (EN.Certificate.SharedKeys.v32773, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v20012, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove108), (EN.Certificate.SharedKeys.v28098, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove71), (EN.Certificate.SharedKeys.v30402, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove91), (EN.Certificate.SharedKeys.v34749, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (EN.Certificate.SharedKeys.v20812, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove101), (EN.Certificate.SharedKeys.v30309, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (EN.Certificate.SharedKeys.v30498, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove92), (EN.Certificate.SharedKeys.v34904, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v29673, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove144), (EN.Certificate.SharedKeys.v34926, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (EN.Certificate.SharedKeys.v34960, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (EN.Certificate.SharedKeys.v35002, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v33113, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (EN.Certificate.SharedKeys.v35044, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35086, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35137, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-449899) 8388608, #[(⟨6, 922, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00530 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1580591) 33554432, #[(⟨4, 31, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 0, 0, #[0, 2, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 0, 0, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 495, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00534, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove150), (EN.Certificate.SharedKeys.v01457, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove151), (EN.Certificate.SharedKeys.v01755, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove152), (EN.Certificate.SharedKeys.v02800, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove153), (EN.Certificate.SharedKeys.v03281, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove154), (EN.Certificate.SharedKeys.v02800, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove155), (EN.Certificate.SharedKeys.v03281, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove156), (EN.Certificate.SharedKeys.v03531, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove157), (EN.Certificate.SharedKeys.v03648, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove158)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00530 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-39705) 2097152, #[(⟨4, 31, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 0, 0, #[1, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 255, 0, 0, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 495, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00537, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove150), (EN.Certificate.SharedKeys.v01453, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove159), (EN.Certificate.SharedKeys.v01755, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove152), (EN.Certificate.SharedKeys.v02795, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove160), (EN.Certificate.SharedKeys.v03281, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove154), (EN.Certificate.SharedKeys.v02795, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove161), (EN.Certificate.SharedKeys.v03281, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove156), (EN.Certificate.SharedKeys.v03527, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove162), (EN.Certificate.SharedKeys.v03648, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove158)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00530 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-141481) 8388608, #[(⟨4, 31, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨5, 187, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00531, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove163), (EN.Certificate.SharedKeys.v02208, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove164), (EN.Certificate.SharedKeys.v02795, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove160), (EN.Certificate.SharedKeys.v02800, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove153), (EN.Certificate.SharedKeys.v03281, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove154), (EN.Certificate.SharedKeys.v03265, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove165), (EN.Certificate.SharedKeys.v03527, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove162), (EN.Certificate.SharedKeys.v03531, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove157), (EN.Certificate.SharedKeys.v03648, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove158)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-141481) 8388608, #[(⟨4, 31, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨5, 187, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01447 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-198201) 33554432, #[(⟨5, 63, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 767, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1887, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1759, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01458, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove159), (EN.Certificate.SharedKeys.v04128, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove166), (EN.Certificate.SharedKeys.v04373, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove167), (EN.Certificate.SharedKeys.v05687, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove168), (EN.Certificate.SharedKeys.v06812, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove169), (EN.Certificate.SharedKeys.v05687, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove170), (EN.Certificate.SharedKeys.v06812, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove171), (EN.Certificate.SharedKeys.v08479, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove172), (EN.Certificate.SharedKeys.v09359, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove173), (EN.Certificate.SharedKeys.v07299, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove174), (EN.Certificate.SharedKeys.v07869, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove175), (EN.Certificate.SharedKeys.v10053, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove176), (EN.Certificate.SharedKeys.v10728, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove177), (EN.Certificate.SharedKeys.v10053, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove178), (EN.Certificate.SharedKeys.v10728, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove179), (EN.Certificate.SharedKeys.v11302, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove180), (EN.Certificate.SharedKeys.v11637, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove181)]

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

end EN.Certificate.ReplayDegreeRows.Rows08352
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08368

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01447 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-948099) 67108864, #[(⟨5, 63, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 247, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 767, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1917, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1789, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01454, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove159), (EN.Certificate.SharedKeys.v04256, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove182), (EN.Certificate.SharedKeys.v04373, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove167), (EN.Certificate.SharedKeys.v06404, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove183), (EN.Certificate.SharedKeys.v06812, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove169), (EN.Certificate.SharedKeys.v06404, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove184), (EN.Certificate.SharedKeys.v06812, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove171), (EN.Certificate.SharedKeys.v09179, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove185), (EN.Certificate.SharedKeys.v09359, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove173), (EN.Certificate.SharedKeys.v07629, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove186), (EN.Certificate.SharedKeys.v07869, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove175), (EN.Certificate.SharedKeys.v10413, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove187), (EN.Certificate.SharedKeys.v10728, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove177), (EN.Certificate.SharedKeys.v10413, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove188), (EN.Certificate.SharedKeys.v10728, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove179), (EN.Certificate.SharedKeys.v11482, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove189), (EN.Certificate.SharedKeys.v11637, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove181)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01447 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1836713) 67108864, #[(⟨5, 63, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 923, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1887, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1917, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2014, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01448, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove159), (EN.Certificate.SharedKeys.v07100, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove190), (EN.Certificate.SharedKeys.v07299, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove174), (EN.Certificate.SharedKeys.v07629, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove186), (EN.Certificate.SharedKeys.v07869, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove175), (EN.Certificate.SharedKeys.v09801, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove191), (EN.Certificate.SharedKeys.v10053, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove176), (EN.Certificate.SharedKeys.v10413, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove187), (EN.Certificate.SharedKeys.v10728, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove177), (EN.Certificate.SharedKeys.v09801, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove192), (EN.Certificate.SharedKeys.v10053, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove178), (EN.Certificate.SharedKeys.v10413, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove188), (EN.Certificate.SharedKeys.v10728, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove179), (EN.Certificate.SharedKeys.v11077, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove193), (EN.Certificate.SharedKeys.v11302, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove180), (EN.Certificate.SharedKeys.v11482, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove189), (EN.Certificate.SharedKeys.v11637, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove181)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01447 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-134929) 67108864, #[(⟨5, 63, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 695, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01450, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove194), (EN.Certificate.SharedKeys.v05263, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove195), (EN.Certificate.SharedKeys.v05687, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove168), (EN.Certificate.SharedKeys.v06404, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove183), (EN.Certificate.SharedKeys.v06812, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove169), (EN.Certificate.SharedKeys.v08393, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove196), (EN.Certificate.SharedKeys.v08479, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove172), (EN.Certificate.SharedKeys.v09179, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove185), (EN.Certificate.SharedKeys.v09359, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove173), (EN.Certificate.SharedKeys.v09801, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove191), (EN.Certificate.SharedKeys.v10053, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove176), (EN.Certificate.SharedKeys.v10413, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove187), (EN.Certificate.SharedKeys.v10728, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove177), (EN.Certificate.SharedKeys.v11077, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove193), (EN.Certificate.SharedKeys.v11302, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove180), (EN.Certificate.SharedKeys.v11482, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove189), (EN.Certificate.SharedKeys.v11637, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove181)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-134929) 67108864, #[(⟨5, 63, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 695, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07097 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-619829) 67108864, #[(⟨6, 923, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44463, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44349, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44477, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07102, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (EN.Certificate.SharedKeys.v16791, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove198), (EN.Certificate.SharedKeys.v17465, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove199), (EN.Certificate.SharedKeys.v19422, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove200), (EN.Certificate.SharedKeys.v20064, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove201), (EN.Certificate.SharedKeys.v19904, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove202), (EN.Certificate.SharedKeys.v20236, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove203), (EN.Certificate.SharedKeys.v23547, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove204), (EN.Certificate.SharedKeys.v23728, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove205), (EN.Certificate.SharedKeys.v24516, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove206), (EN.Certificate.SharedKeys.v25086, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove207), (EN.Certificate.SharedKeys.v26569, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove208), (EN.Certificate.SharedKeys.v28190, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove209), (EN.Certificate.SharedKeys.v27635, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove210), (EN.Certificate.SharedKeys.v28709, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove211), (EN.Certificate.SharedKeys.v32265, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove212), (EN.Certificate.SharedKeys.v32774, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (EN.Certificate.SharedKeys.v24516, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove214), (EN.Certificate.SharedKeys.v25086, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove215), (EN.Certificate.SharedKeys.v26569, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove216), (EN.Certificate.SharedKeys.v28190, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove217), (EN.Certificate.SharedKeys.v27635, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove218), (EN.Certificate.SharedKeys.v28709, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove219), (EN.Certificate.SharedKeys.v32265, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove220), (EN.Certificate.SharedKeys.v32774, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (EN.Certificate.SharedKeys.v34685, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove222), (EN.Certificate.SharedKeys.v34750, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove223), (EN.Certificate.SharedKeys.v34871, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove224), (EN.Certificate.SharedKeys.v35169, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (EN.Certificate.SharedKeys.v34969, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove226), (EN.Certificate.SharedKeys.v35225, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (EN.Certificate.SharedKeys.v35325, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (EN.Certificate.SharedKeys.v35437, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07097 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-797681) 67108864, #[(⟨6, 923, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44010, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44463, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44473, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44477, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58997, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07101, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (EN.Certificate.SharedKeys.v17032, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove230), (EN.Certificate.SharedKeys.v17465, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove199), (EN.Certificate.SharedKeys.v19453, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove231), (EN.Certificate.SharedKeys.v20064, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove201), (EN.Certificate.SharedKeys.v20117, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove232), (EN.Certificate.SharedKeys.v20236, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove203), (EN.Certificate.SharedKeys.v23666, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove233), (EN.Certificate.SharedKeys.v23728, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove205), (EN.Certificate.SharedKeys.v24711, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove234), (EN.Certificate.SharedKeys.v25086, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove207), (EN.Certificate.SharedKeys.v26624, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove235), (EN.Certificate.SharedKeys.v28190, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove209), (EN.Certificate.SharedKeys.v28478, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove236), (EN.Certificate.SharedKeys.v28709, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove211), (EN.Certificate.SharedKeys.v32642, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove237), (EN.Certificate.SharedKeys.v32774, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (EN.Certificate.SharedKeys.v24711, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove238), (EN.Certificate.SharedKeys.v25086, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove215), (EN.Certificate.SharedKeys.v26624, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove239), (EN.Certificate.SharedKeys.v28190, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove217), (EN.Certificate.SharedKeys.v28478, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove240), (EN.Certificate.SharedKeys.v28709, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove219), (EN.Certificate.SharedKeys.v32642, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove241), (EN.Certificate.SharedKeys.v32774, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (EN.Certificate.SharedKeys.v34716, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove242), (EN.Certificate.SharedKeys.v34750, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove223), (EN.Certificate.SharedKeys.v35138, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove243), (EN.Certificate.SharedKeys.v35169, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (EN.Certificate.SharedKeys.v35194, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove244), (EN.Certificate.SharedKeys.v35225, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (EN.Certificate.SharedKeys.v35376, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (EN.Certificate.SharedKeys.v35437, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07097 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-901053) 67108864, #[(⟨6, 923, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6641, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44010, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44463, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48052, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07100, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (EN.Certificate.SharedKeys.v17742, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove246), (EN.Certificate.SharedKeys.v19422, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove200), (EN.Certificate.SharedKeys.v19453, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove231), (EN.Certificate.SharedKeys.v20064, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove201), (EN.Certificate.SharedKeys.v23501, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove247), (EN.Certificate.SharedKeys.v23547, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove204), (EN.Certificate.SharedKeys.v23666, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove233), (EN.Certificate.SharedKeys.v23728, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove205), (EN.Certificate.SharedKeys.v22748, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove248), (EN.Certificate.SharedKeys.v26569, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove208), (EN.Certificate.SharedKeys.v26624, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove235), (EN.Certificate.SharedKeys.v28190, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove209), (EN.Certificate.SharedKeys.v32155, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove249), (EN.Certificate.SharedKeys.v32265, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove212), (EN.Certificate.SharedKeys.v32642, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove237), (EN.Certificate.SharedKeys.v32774, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (EN.Certificate.SharedKeys.v22748, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove250), (EN.Certificate.SharedKeys.v26569, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove216), (EN.Certificate.SharedKeys.v26624, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove239), (EN.Certificate.SharedKeys.v28190, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove217), (EN.Certificate.SharedKeys.v32155, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove251), (EN.Certificate.SharedKeys.v32265, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove220), (EN.Certificate.SharedKeys.v32642, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove241), (EN.Certificate.SharedKeys.v32774, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (EN.Certificate.SharedKeys.v30518, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove252), (EN.Certificate.SharedKeys.v34871, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove224), (EN.Certificate.SharedKeys.v35138, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove243), (EN.Certificate.SharedKeys.v35169, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (EN.Certificate.SharedKeys.v35274, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove253), (EN.Certificate.SharedKeys.v35325, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (EN.Certificate.SharedKeys.v35376, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (EN.Certificate.SharedKeys.v35437, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07097 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1142511) 33554432, #[(⟨6, 923, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7152, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44349, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44473, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44477, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59066, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07099, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (EN.Certificate.SharedKeys.v19391, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove254), (EN.Certificate.SharedKeys.v19904, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove202), (EN.Certificate.SharedKeys.v20117, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove232), (EN.Certificate.SharedKeys.v20236, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove203), (EN.Certificate.SharedKeys.v23501, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove247), (EN.Certificate.SharedKeys.v23547, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove204), (EN.Certificate.SharedKeys.v23666, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove233), (EN.Certificate.SharedKeys.v23728, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove205), (EN.Certificate.SharedKeys.v27510, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove255), (EN.Certificate.SharedKeys.v27635, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove210), (EN.Certificate.SharedKeys.v28478, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove236), (EN.Certificate.SharedKeys.v28709, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove211), (EN.Certificate.SharedKeys.v32155, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove249), (EN.Certificate.SharedKeys.v32265, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove212), (EN.Certificate.SharedKeys.v32642, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove237), (EN.Certificate.SharedKeys.v32774, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (EN.Certificate.SharedKeys.v27510, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove256), (EN.Certificate.SharedKeys.v27635, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove218), (EN.Certificate.SharedKeys.v28478, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove240), (EN.Certificate.SharedKeys.v28709, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove219), (EN.Certificate.SharedKeys.v32155, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove251), (EN.Certificate.SharedKeys.v32265, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove220), (EN.Certificate.SharedKeys.v32642, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove241), (EN.Certificate.SharedKeys.v32774, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (EN.Certificate.SharedKeys.v34927, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove257), (EN.Certificate.SharedKeys.v34969, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove226), (EN.Certificate.SharedKeys.v35194, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove244), (EN.Certificate.SharedKeys.v35225, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (EN.Certificate.SharedKeys.v35274, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove253), (EN.Certificate.SharedKeys.v35325, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (EN.Certificate.SharedKeys.v35376, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (EN.Certificate.SharedKeys.v35437, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07097 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-181845) 33554432, #[(⟨6, 923, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07098, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove258), (EN.Certificate.SharedKeys.v21852, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove259), (EN.Certificate.SharedKeys.v24516, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove206), (EN.Certificate.SharedKeys.v24711, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove234), (EN.Certificate.SharedKeys.v25086, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove207), (EN.Certificate.SharedKeys.v22748, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove248), (EN.Certificate.SharedKeys.v26569, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove208), (EN.Certificate.SharedKeys.v26624, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove235), (EN.Certificate.SharedKeys.v28190, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove209), (EN.Certificate.SharedKeys.v27510, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove255), (EN.Certificate.SharedKeys.v27635, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove210), (EN.Certificate.SharedKeys.v28478, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove236), (EN.Certificate.SharedKeys.v28709, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove211), (EN.Certificate.SharedKeys.v32155, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove249), (EN.Certificate.SharedKeys.v32265, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove212), (EN.Certificate.SharedKeys.v32642, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove237), (EN.Certificate.SharedKeys.v32774, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (EN.Certificate.SharedKeys.v28100, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove260), (EN.Certificate.SharedKeys.v34685, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove222), (EN.Certificate.SharedKeys.v34716, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove242), (EN.Certificate.SharedKeys.v34750, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove223), (EN.Certificate.SharedKeys.v30518, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove252), (EN.Certificate.SharedKeys.v34871, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove224), (EN.Certificate.SharedKeys.v35138, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove243), (EN.Certificate.SharedKeys.v35169, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (EN.Certificate.SharedKeys.v34927, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove257), (EN.Certificate.SharedKeys.v34969, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove226), (EN.Certificate.SharedKeys.v35194, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove244), (EN.Certificate.SharedKeys.v35225, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (EN.Certificate.SharedKeys.v35274, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove253), (EN.Certificate.SharedKeys.v35325, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (EN.Certificate.SharedKeys.v35376, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove245), (EN.Certificate.SharedKeys.v35437, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-181845) 33554432, #[(⟨6, 923, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01484 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-366453) 67108864, #[(⟨5, 63, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 255, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 767, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1887, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1919, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1759, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01495, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove159), (EN.Certificate.SharedKeys.v04140, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove261), (EN.Certificate.SharedKeys.v04384, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove167), (EN.Certificate.SharedKeys.v05713, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove168), (EN.Certificate.SharedKeys.v06831, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove169), (EN.Certificate.SharedKeys.v05713, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove170), (EN.Certificate.SharedKeys.v06831, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove171), (EN.Certificate.SharedKeys.v08495, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove172), (EN.Certificate.SharedKeys.v09377, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove173), (EN.Certificate.SharedKeys.v07305, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove262), (EN.Certificate.SharedKeys.v07881, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove175), (EN.Certificate.SharedKeys.v10072, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove176), (EN.Certificate.SharedKeys.v10747, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove177), (EN.Certificate.SharedKeys.v10072, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove178), (EN.Certificate.SharedKeys.v10747, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove179), (EN.Certificate.SharedKeys.v11315, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove180), (EN.Certificate.SharedKeys.v11650, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove181)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01484 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (371713) 67108864, #[(⟨5, 63, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 247, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 767, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1917, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1919, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1789, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01491, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove159), (EN.Certificate.SharedKeys.v04267, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove182), (EN.Certificate.SharedKeys.v04384, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove167), (EN.Certificate.SharedKeys.v06425, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove183), (EN.Certificate.SharedKeys.v06831, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove169), (EN.Certificate.SharedKeys.v06425, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove184), (EN.Certificate.SharedKeys.v06831, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove171), (EN.Certificate.SharedKeys.v09192, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove185), (EN.Certificate.SharedKeys.v09377, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove173), (EN.Certificate.SharedKeys.v07633, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove186), (EN.Certificate.SharedKeys.v07881, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove175), (EN.Certificate.SharedKeys.v10427, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove187), (EN.Certificate.SharedKeys.v10747, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove177), (EN.Certificate.SharedKeys.v10427, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove188), (EN.Certificate.SharedKeys.v10747, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove179), (EN.Certificate.SharedKeys.v11495, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove189), (EN.Certificate.SharedKeys.v11650, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove181)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01484 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-346849) 67108864, #[(⟨5, 63, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 923, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1887, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1917, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1919, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2014, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01485, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove159), (EN.Certificate.SharedKeys.v07106, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove190), (EN.Certificate.SharedKeys.v07305, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove262), (EN.Certificate.SharedKeys.v07633, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove186), (EN.Certificate.SharedKeys.v07881, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove175), (EN.Certificate.SharedKeys.v09815, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove191), (EN.Certificate.SharedKeys.v10072, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove176), (EN.Certificate.SharedKeys.v10427, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove187), (EN.Certificate.SharedKeys.v10747, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove177), (EN.Certificate.SharedKeys.v09815, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove192), (EN.Certificate.SharedKeys.v10072, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove178), (EN.Certificate.SharedKeys.v10427, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove188), (EN.Certificate.SharedKeys.v10747, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove179), (EN.Certificate.SharedKeys.v11090, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove193), (EN.Certificate.SharedKeys.v11315, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove180), (EN.Certificate.SharedKeys.v11495, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove189), (EN.Certificate.SharedKeys.v11650, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove181)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01484 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-8117) 67108864, #[(⟨5, 63, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 695, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01487, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove194), (EN.Certificate.SharedKeys.v05277, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove195), (EN.Certificate.SharedKeys.v05713, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove168), (EN.Certificate.SharedKeys.v06425, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove183), (EN.Certificate.SharedKeys.v06831, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove169), (EN.Certificate.SharedKeys.v08399, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove196), (EN.Certificate.SharedKeys.v08495, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove172), (EN.Certificate.SharedKeys.v09192, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove185), (EN.Certificate.SharedKeys.v09377, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove173), (EN.Certificate.SharedKeys.v09815, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove191), (EN.Certificate.SharedKeys.v10072, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove176), (EN.Certificate.SharedKeys.v10427, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove187), (EN.Certificate.SharedKeys.v10747, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove177), (EN.Certificate.SharedKeys.v11090, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove193), (EN.Certificate.SharedKeys.v11315, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove180), (EN.Certificate.SharedKeys.v11495, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove189), (EN.Certificate.SharedKeys.v11650, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove181)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-8117) 67108864, #[(⟨5, 63, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 695, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07103 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-32291) 8388608, #[(⟨6, 923, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42415, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44463, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44349, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44477, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58935, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07108, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove197), (EN.Certificate.SharedKeys.v16792, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove198), (EN.Certificate.SharedKeys.v17466, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove199), (EN.Certificate.SharedKeys.v19407, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove200), (EN.Certificate.SharedKeys.v20065, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove201), (EN.Certificate.SharedKeys.v19905, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove202), (EN.Certificate.SharedKeys.v20238, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove203), (EN.Certificate.SharedKeys.v23548, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove204), (EN.Certificate.SharedKeys.v23730, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove205), (EN.Certificate.SharedKeys.v24518, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove206), (EN.Certificate.SharedKeys.v25087, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove207), (EN.Certificate.SharedKeys.v26545, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove208), (EN.Certificate.SharedKeys.v28191, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove209), (EN.Certificate.SharedKeys.v27638, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove210), (EN.Certificate.SharedKeys.v28712, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove211), (EN.Certificate.SharedKeys.v32267, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove212), (EN.Certificate.SharedKeys.v32776, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove213), (EN.Certificate.SharedKeys.v24518, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove214), (EN.Certificate.SharedKeys.v25087, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove215), (EN.Certificate.SharedKeys.v26545, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove216), (EN.Certificate.SharedKeys.v28191, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove217), (EN.Certificate.SharedKeys.v27638, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove218), (EN.Certificate.SharedKeys.v28712, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove219), (EN.Certificate.SharedKeys.v32267, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove220), (EN.Certificate.SharedKeys.v32776, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove221), (EN.Certificate.SharedKeys.v34687, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove222), (EN.Certificate.SharedKeys.v34752, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove223), (EN.Certificate.SharedKeys.v34872, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove224), (EN.Certificate.SharedKeys.v35170, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove225), (EN.Certificate.SharedKeys.v34970, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove226), (EN.Certificate.SharedKeys.v35226, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove227), (EN.Certificate.SharedKeys.v35326, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove228), (EN.Certificate.SharedKeys.v35438, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove229)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08368
end
