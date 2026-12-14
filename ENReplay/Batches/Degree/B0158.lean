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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayCompact.Counts6Part019
public import EN.Certificate.ReplayDegreeMaskMoves.Rows09984
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P007
public import ENReplay.Keys.P016
public import ENReplay.Keys.P018
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P025
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
public import ENReplay.Keys.P031
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P036
public import ENReplay.Keys.P044
public import ENReplay.Keys.P051
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P062
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187
public import ENReplay.Keys.P005
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P017
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P026

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows10112

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08500 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (210631) 67108864, #[(⟨6, 1759, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7087, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08504, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v18898, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove205), (EN.Certificate.SharedKeys.v19307, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove159), (EN.Certificate.SharedKeys.v20861, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (EN.Certificate.SharedKeys.v20918, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v25937, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove206), (EN.Certificate.SharedKeys.v26401, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove163), (EN.Certificate.SharedKeys.v30590, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (EN.Certificate.SharedKeys.v30715, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v25939, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove207), (EN.Certificate.SharedKeys.v26403, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove167), (EN.Certificate.SharedKeys.v30592, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove194), (EN.Certificate.SharedKeys.v30716, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v30608, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove208), (EN.Certificate.SharedKeys.v30731, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove171), (EN.Certificate.SharedKeys.v36971, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v36996, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34974, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove209), (EN.Certificate.SharedKeys.v35102, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (EN.Certificate.SharedKeys.v35731, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35831, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v37414, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove210), (EN.Certificate.SharedKeys.v37469, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove179), (EN.Certificate.SharedKeys.v37705, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37770, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v37415, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove211), (EN.Certificate.SharedKeys.v37470, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (EN.Certificate.SharedKeys.v37706, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37771, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v37723, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove212), (EN.Certificate.SharedKeys.v37788, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37824, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37844, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08500 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-43273) 16777216, #[(⟨6, 1759, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7087, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08503, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v18902, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove214), (EN.Certificate.SharedKeys.v19312, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove161), (EN.Certificate.SharedKeys.v25925, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove191), (EN.Certificate.SharedKeys.v26388, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (EN.Certificate.SharedKeys.v25937, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove206), (EN.Certificate.SharedKeys.v26401, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove163), (EN.Certificate.SharedKeys.v30590, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (EN.Certificate.SharedKeys.v30715, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v20868, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove215), (EN.Certificate.SharedKeys.v20923, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove169), (EN.Certificate.SharedKeys.v30600, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove195), (EN.Certificate.SharedKeys.v30724, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v30608, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove208), (EN.Certificate.SharedKeys.v30731, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove171), (EN.Certificate.SharedKeys.v36971, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v36996, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34985, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove216), (EN.Certificate.SharedKeys.v35120, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove177), (EN.Certificate.SharedKeys.v37402, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (EN.Certificate.SharedKeys.v37457, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37414, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove210), (EN.Certificate.SharedKeys.v37469, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove179), (EN.Certificate.SharedKeys.v37705, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37770, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v35743, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove217), (EN.Certificate.SharedKeys.v35849, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove185), (EN.Certificate.SharedKeys.v37715, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37780, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37723, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove212), (EN.Certificate.SharedKeys.v37788, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37824, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37844, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08500 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-327465) 67108864, #[(⟨6, 1759, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7087, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08502, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v18905, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove236), (EN.Certificate.SharedKeys.v19315, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove165), (EN.Certificate.SharedKeys.v25926, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove193), (EN.Certificate.SharedKeys.v26389, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (EN.Certificate.SharedKeys.v25939, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove207), (EN.Certificate.SharedKeys.v26403, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove167), (EN.Certificate.SharedKeys.v30592, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove194), (EN.Certificate.SharedKeys.v30716, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v20868, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove215), (EN.Certificate.SharedKeys.v20923, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove169), (EN.Certificate.SharedKeys.v30600, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove195), (EN.Certificate.SharedKeys.v30724, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v30608, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove208), (EN.Certificate.SharedKeys.v30731, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove171), (EN.Certificate.SharedKeys.v36971, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v36996, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34987, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove219), (EN.Certificate.SharedKeys.v35122, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove181), (EN.Certificate.SharedKeys.v37403, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (EN.Certificate.SharedKeys.v37458, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37415, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove211), (EN.Certificate.SharedKeys.v37470, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (EN.Certificate.SharedKeys.v37706, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37771, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v35743, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove217), (EN.Certificate.SharedKeys.v35849, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove185), (EN.Certificate.SharedKeys.v37715, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37780, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37723, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove212), (EN.Certificate.SharedKeys.v37788, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37824, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37844, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08500 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-505295) 67108864, #[(⟨6, 1759, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58935, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08501, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v34689, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove218), (EN.Certificate.SharedKeys.v34704, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove173), (EN.Certificate.SharedKeys.v34966, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (EN.Certificate.SharedKeys.v35093, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v34974, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove209), (EN.Certificate.SharedKeys.v35102, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (EN.Certificate.SharedKeys.v35731, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35831, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v34985, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove216), (EN.Certificate.SharedKeys.v35120, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove177), (EN.Certificate.SharedKeys.v37402, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (EN.Certificate.SharedKeys.v37457, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37414, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove210), (EN.Certificate.SharedKeys.v37469, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove179), (EN.Certificate.SharedKeys.v37705, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37770, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v34987, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove219), (EN.Certificate.SharedKeys.v35122, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove181), (EN.Certificate.SharedKeys.v37403, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (EN.Certificate.SharedKeys.v37458, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37415, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove211), (EN.Certificate.SharedKeys.v37470, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (EN.Certificate.SharedKeys.v37706, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37771, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v35743, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove217), (EN.Certificate.SharedKeys.v35849, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove185), (EN.Certificate.SharedKeys.v37715, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37780, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37723, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove212), (EN.Certificate.SharedKeys.v37788, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37824, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37844, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03597 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-4271309) 67108864, #[(⟨5, 495, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03602, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove125), (EN.Certificate.SharedKeys.v08513, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v11300, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove127), (EN.Certificate.SharedKeys.v11326, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove128), (EN.Certificate.SharedKeys.v11858, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (EN.Certificate.SharedKeys.v11373, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove130), (EN.Certificate.SharedKeys.v14940, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove131), (EN.Certificate.SharedKeys.v14980, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove132), (EN.Certificate.SharedKeys.v15552, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (EN.Certificate.SharedKeys.v11394, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove134), (EN.Certificate.SharedKeys.v14954, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove135), (EN.Certificate.SharedKeys.v14987, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove136), (EN.Certificate.SharedKeys.v15558, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove137), (EN.Certificate.SharedKeys.v11881, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove138), (EN.Certificate.SharedKeys.v15602, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove139), (EN.Certificate.SharedKeys.v15620, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove140), (EN.Certificate.SharedKeys.v15874, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove141)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03597 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-784711) 8388608, #[(⟨5, 495, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03601, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove125), (EN.Certificate.SharedKeys.v09215, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove142), (EN.Certificate.SharedKeys.v11300, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove127), (EN.Certificate.SharedKeys.v11509, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove143), (EN.Certificate.SharedKeys.v11858, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (EN.Certificate.SharedKeys.v13691, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove144), (EN.Certificate.SharedKeys.v14940, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove131), (EN.Certificate.SharedKeys.v15160, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove237), (EN.Certificate.SharedKeys.v15552, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (EN.Certificate.SharedKeys.v13719, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove146), (EN.Certificate.SharedKeys.v14954, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove135), (EN.Certificate.SharedKeys.v15173, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove147), (EN.Certificate.SharedKeys.v15558, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove137), (EN.Certificate.SharedKeys.v15222, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove148), (EN.Certificate.SharedKeys.v15602, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove139), (EN.Certificate.SharedKeys.v15817, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove238), (EN.Certificate.SharedKeys.v15874, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove141)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03597 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-167065) 8388608, #[(⟨5, 495, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03600, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove125), (EN.Certificate.SharedKeys.v09242, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove150), (EN.Certificate.SharedKeys.v11326, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove128), (EN.Certificate.SharedKeys.v11509, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove143), (EN.Certificate.SharedKeys.v11858, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (EN.Certificate.SharedKeys.v13653, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove151), (EN.Certificate.SharedKeys.v14980, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove132), (EN.Certificate.SharedKeys.v15160, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove237), (EN.Certificate.SharedKeys.v15552, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (EN.Certificate.SharedKeys.v13752, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove152), (EN.Certificate.SharedKeys.v14987, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove136), (EN.Certificate.SharedKeys.v15173, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove147), (EN.Certificate.SharedKeys.v15558, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove137), (EN.Certificate.SharedKeys.v15193, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove234), (EN.Certificate.SharedKeys.v15620, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove140), (EN.Certificate.SharedKeys.v15817, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove238), (EN.Certificate.SharedKeys.v15874, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove141)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03597 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-428695) 33554432, #[(⟨5, 495, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03599, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove125), (EN.Certificate.SharedKeys.v09256, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove239), (EN.Certificate.SharedKeys.v11373, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove130), (EN.Certificate.SharedKeys.v13691, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove144), (EN.Certificate.SharedKeys.v14940, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove131), (EN.Certificate.SharedKeys.v13653, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove151), (EN.Certificate.SharedKeys.v14980, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove132), (EN.Certificate.SharedKeys.v15160, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove237), (EN.Certificate.SharedKeys.v15552, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (EN.Certificate.SharedKeys.v11574, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove240), (EN.Certificate.SharedKeys.v11881, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove138), (EN.Certificate.SharedKeys.v15222, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove148), (EN.Certificate.SharedKeys.v15602, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove139), (EN.Certificate.SharedKeys.v15193, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove234), (EN.Certificate.SharedKeys.v15620, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove140), (EN.Certificate.SharedKeys.v15817, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove238), (EN.Certificate.SharedKeys.v15874, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove141)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03597 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2895387) 67108864, #[(⟨5, 495, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03598, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove125), (EN.Certificate.SharedKeys.v09343, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove235), (EN.Certificate.SharedKeys.v11394, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove134), (EN.Certificate.SharedKeys.v13719, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove146), (EN.Certificate.SharedKeys.v14954, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove135), (EN.Certificate.SharedKeys.v13752, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove152), (EN.Certificate.SharedKeys.v14987, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove136), (EN.Certificate.SharedKeys.v15173, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove147), (EN.Certificate.SharedKeys.v15558, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove137), (EN.Certificate.SharedKeys.v11574, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove240), (EN.Certificate.SharedKeys.v11881, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove138), (EN.Certificate.SharedKeys.v15222, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove148), (EN.Certificate.SharedKeys.v15602, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove139), (EN.Certificate.SharedKeys.v15193, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove234), (EN.Certificate.SharedKeys.v15620, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove140), (EN.Certificate.SharedKeys.v15817, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove238), (EN.Certificate.SharedKeys.v15874, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove141)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08507 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-505815) 67108864, #[(⟨6, 1759, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08513, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v17725, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove157), (EN.Certificate.SharedKeys.v19300, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (EN.Certificate.SharedKeys.v19305, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove159), (EN.Certificate.SharedKeys.v20919, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v19313, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove161), (EN.Certificate.SharedKeys.v26391, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (EN.Certificate.SharedKeys.v26398, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove163), (EN.Certificate.SharedKeys.v30717, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v19316, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove165), (EN.Certificate.SharedKeys.v26393, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (EN.Certificate.SharedKeys.v26399, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove167), (EN.Certificate.SharedKeys.v30718, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v20924, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove169), (EN.Certificate.SharedKeys.v30726, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v30730, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove171), (EN.Certificate.SharedKeys.v36997, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34705, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove173), (EN.Certificate.SharedKeys.v35094, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v35101, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (EN.Certificate.SharedKeys.v35833, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v35121, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove177), (EN.Certificate.SharedKeys.v37459, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37467, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove179), (EN.Certificate.SharedKeys.v37772, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v35123, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove181), (EN.Certificate.SharedKeys.v37460, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37468, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (EN.Certificate.SharedKeys.v37773, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v35850, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove185), (EN.Certificate.SharedKeys.v37781, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37787, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37845, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08507 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (122487) 33554432, #[(⟨6, 1759, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08512, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v18892, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove189), (EN.Certificate.SharedKeys.v19300, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (EN.Certificate.SharedKeys.v20863, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (EN.Certificate.SharedKeys.v20919, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v25928, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove191), (EN.Certificate.SharedKeys.v26391, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (EN.Certificate.SharedKeys.v30593, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (EN.Certificate.SharedKeys.v30717, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v25930, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove193), (EN.Certificate.SharedKeys.v26393, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (EN.Certificate.SharedKeys.v30595, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove194), (EN.Certificate.SharedKeys.v30718, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v30602, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove195), (EN.Certificate.SharedKeys.v30726, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v36972, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v36997, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34967, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (EN.Certificate.SharedKeys.v35094, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v35733, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35833, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v37404, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (EN.Certificate.SharedKeys.v37459, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37707, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37772, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v37405, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (EN.Certificate.SharedKeys.v37460, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37708, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37773, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v37716, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37781, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37825, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37845, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08507 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-502113) 67108864, #[(⟨6, 1759, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7087, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08511, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v18896, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove205), (EN.Certificate.SharedKeys.v19305, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove159), (EN.Certificate.SharedKeys.v20863, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (EN.Certificate.SharedKeys.v20919, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v25934, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove206), (EN.Certificate.SharedKeys.v26398, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove163), (EN.Certificate.SharedKeys.v30593, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (EN.Certificate.SharedKeys.v30717, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v25935, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove207), (EN.Certificate.SharedKeys.v26399, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove167), (EN.Certificate.SharedKeys.v30595, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove194), (EN.Certificate.SharedKeys.v30718, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v30606, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove208), (EN.Certificate.SharedKeys.v30730, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove171), (EN.Certificate.SharedKeys.v36972, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v36997, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34973, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove209), (EN.Certificate.SharedKeys.v35101, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (EN.Certificate.SharedKeys.v35733, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35833, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v37412, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove210), (EN.Certificate.SharedKeys.v37467, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove179), (EN.Certificate.SharedKeys.v37707, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37772, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v37413, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove211), (EN.Certificate.SharedKeys.v37468, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (EN.Certificate.SharedKeys.v37708, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37773, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v37722, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove212), (EN.Certificate.SharedKeys.v37787, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37825, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37845, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08507 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1317) 524288, #[(⟨6, 1759, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7087, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08510, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v18903, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove214), (EN.Certificate.SharedKeys.v19313, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove161), (EN.Certificate.SharedKeys.v25928, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove191), (EN.Certificate.SharedKeys.v26391, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (EN.Certificate.SharedKeys.v25934, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove206), (EN.Certificate.SharedKeys.v26398, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove163), (EN.Certificate.SharedKeys.v30593, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (EN.Certificate.SharedKeys.v30717, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v20869, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove215), (EN.Certificate.SharedKeys.v20924, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove169), (EN.Certificate.SharedKeys.v30602, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove195), (EN.Certificate.SharedKeys.v30726, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v30606, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove208), (EN.Certificate.SharedKeys.v30730, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove171), (EN.Certificate.SharedKeys.v36972, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v36997, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34986, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove216), (EN.Certificate.SharedKeys.v35121, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove177), (EN.Certificate.SharedKeys.v37404, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (EN.Certificate.SharedKeys.v37459, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37412, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove210), (EN.Certificate.SharedKeys.v37467, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove179), (EN.Certificate.SharedKeys.v37707, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37772, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v35744, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove217), (EN.Certificate.SharedKeys.v35850, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove185), (EN.Certificate.SharedKeys.v37716, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37781, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37722, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove212), (EN.Certificate.SharedKeys.v37787, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37825, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37845, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08507 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (534229) 67108864, #[(⟨6, 1759, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7087, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08509, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v18906, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove236), (EN.Certificate.SharedKeys.v19316, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove165), (EN.Certificate.SharedKeys.v25930, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove193), (EN.Certificate.SharedKeys.v26393, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (EN.Certificate.SharedKeys.v25935, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove207), (EN.Certificate.SharedKeys.v26399, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove167), (EN.Certificate.SharedKeys.v30595, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove194), (EN.Certificate.SharedKeys.v30718, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v20869, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove215), (EN.Certificate.SharedKeys.v20924, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove169), (EN.Certificate.SharedKeys.v30602, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove195), (EN.Certificate.SharedKeys.v30726, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v30606, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove208), (EN.Certificate.SharedKeys.v30730, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove171), (EN.Certificate.SharedKeys.v36972, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v36997, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34988, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove219), (EN.Certificate.SharedKeys.v35123, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove181), (EN.Certificate.SharedKeys.v37405, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (EN.Certificate.SharedKeys.v37460, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37413, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove211), (EN.Certificate.SharedKeys.v37468, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (EN.Certificate.SharedKeys.v37708, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37773, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v35744, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove217), (EN.Certificate.SharedKeys.v35850, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove185), (EN.Certificate.SharedKeys.v37716, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37781, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37722, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove212), (EN.Certificate.SharedKeys.v37787, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37825, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37845, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08507 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (183643) 33554432, #[(⟨6, 1759, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58935, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08508, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v34690, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove218), (EN.Certificate.SharedKeys.v34705, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove173), (EN.Certificate.SharedKeys.v34967, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (EN.Certificate.SharedKeys.v35094, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v34973, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove209), (EN.Certificate.SharedKeys.v35101, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (EN.Certificate.SharedKeys.v35733, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35833, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v34986, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove216), (EN.Certificate.SharedKeys.v35121, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove177), (EN.Certificate.SharedKeys.v37404, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (EN.Certificate.SharedKeys.v37459, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37412, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove210), (EN.Certificate.SharedKeys.v37467, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove179), (EN.Certificate.SharedKeys.v37707, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37772, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v34988, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove219), (EN.Certificate.SharedKeys.v35123, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove181), (EN.Certificate.SharedKeys.v37405, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (EN.Certificate.SharedKeys.v37460, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37413, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove211), (EN.Certificate.SharedKeys.v37468, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (EN.Certificate.SharedKeys.v37708, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37773, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v35744, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove217), (EN.Certificate.SharedKeys.v35850, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove185), (EN.Certificate.SharedKeys.v37716, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37781, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37722, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove212), (EN.Certificate.SharedKeys.v37787, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37825, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37845, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08514 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1530845) 67108864, #[(⟨6, 1759, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 15295, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48063, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 111615, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 61119, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 112127, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 112639, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08517, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v17726, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove157), (EN.Certificate.SharedKeys.v19322, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (EN.Certificate.SharedKeys.v19322, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove159), (EN.Certificate.SharedKeys.v20925, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v19322, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove161), (EN.Certificate.SharedKeys.v26410, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (EN.Certificate.SharedKeys.v26410, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove163), (EN.Certificate.SharedKeys.v30733, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v19322, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove165), (EN.Certificate.SharedKeys.v26410, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (EN.Certificate.SharedKeys.v26410, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove167), (EN.Certificate.SharedKeys.v30733, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v20925, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove169), (EN.Certificate.SharedKeys.v30733, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v30733, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove171), (EN.Certificate.SharedKeys.v36998, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34707, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove173), (EN.Certificate.SharedKeys.v35111, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v35111, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (EN.Certificate.SharedKeys.v35841, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v35111, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove177), (EN.Certificate.SharedKeys.v37471, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37471, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove179), (EN.Certificate.SharedKeys.v37789, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v35111, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove181), (EN.Certificate.SharedKeys.v37471, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37471, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (EN.Certificate.SharedKeys.v37789, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v35841, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove185), (EN.Certificate.SharedKeys.v37789, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37789, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37846, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10112
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10128

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08514 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-120093) 33554432, #[(⟨6, 1759, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7087, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48063, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 111614, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 112127, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 112638, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08516, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove241), (EN.Certificate.SharedKeys.v18907, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove189), (EN.Certificate.SharedKeys.v19322, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (EN.Certificate.SharedKeys.v20871, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (EN.Certificate.SharedKeys.v20925, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v25940, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove191), (EN.Certificate.SharedKeys.v26410, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (EN.Certificate.SharedKeys.v30610, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (EN.Certificate.SharedKeys.v30733, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v25940, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove193), (EN.Certificate.SharedKeys.v26410, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (EN.Certificate.SharedKeys.v30610, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove194), (EN.Certificate.SharedKeys.v30733, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v30610, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove195), (EN.Certificate.SharedKeys.v30733, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v36973, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v36998, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34976, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (EN.Certificate.SharedKeys.v35111, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v35735, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35841, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v37416, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (EN.Certificate.SharedKeys.v37471, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37724, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37789, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v37416, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (EN.Certificate.SharedKeys.v37471, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37724, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37789, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v37724, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37789, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37826, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37846, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-120093) 33554432, #[(⟨6, 1759, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7087, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48063, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 111614, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 112127, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 112638, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08514 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-120093) 33554432, #[(⟨6, 1759, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7087, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48063, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15279, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 112127, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 61115, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08516, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove241), (EN.Certificate.SharedKeys.v18907, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove189), (EN.Certificate.SharedKeys.v19322, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (EN.Certificate.SharedKeys.v20871, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (EN.Certificate.SharedKeys.v20925, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v25940, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove191), (EN.Certificate.SharedKeys.v26410, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (EN.Certificate.SharedKeys.v30610, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (EN.Certificate.SharedKeys.v30733, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v25940, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove193), (EN.Certificate.SharedKeys.v26410, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (EN.Certificate.SharedKeys.v30610, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove194), (EN.Certificate.SharedKeys.v30733, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v30610, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove195), (EN.Certificate.SharedKeys.v30733, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v36973, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v36998, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34976, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (EN.Certificate.SharedKeys.v35111, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v35735, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35841, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v37416, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (EN.Certificate.SharedKeys.v37471, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37724, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37789, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v37416, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (EN.Certificate.SharedKeys.v37471, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37724, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37789, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v37724, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37789, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37826, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37846, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-120093) 33554432, #[(⟨6, 1759, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7087, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48063, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15279, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 112127, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 61115, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08514 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1742687) 67108864, #[(⟨6, 1759, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 59071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 61115, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111998, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 111999, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 112126, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 112127, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 112638, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08515, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v34692, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove218), (EN.Certificate.SharedKeys.v34707, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove173), (EN.Certificate.SharedKeys.v34976, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (EN.Certificate.SharedKeys.v35111, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v34976, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove209), (EN.Certificate.SharedKeys.v35111, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (EN.Certificate.SharedKeys.v35735, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35841, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v34976, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove216), (EN.Certificate.SharedKeys.v35111, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove177), (EN.Certificate.SharedKeys.v37416, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (EN.Certificate.SharedKeys.v37471, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37416, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove210), (EN.Certificate.SharedKeys.v37471, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove179), (EN.Certificate.SharedKeys.v37724, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37789, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v34976, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove219), (EN.Certificate.SharedKeys.v35111, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove181), (EN.Certificate.SharedKeys.v37416, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (EN.Certificate.SharedKeys.v37471, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37416, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove211), (EN.Certificate.SharedKeys.v37471, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (EN.Certificate.SharedKeys.v37724, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37789, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v35735, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove217), (EN.Certificate.SharedKeys.v35841, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove185), (EN.Certificate.SharedKeys.v37724, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37789, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37724, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove212), (EN.Certificate.SharedKeys.v37789, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37826, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37846, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08518 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (16749) 33554432, #[(⟨6, 1759, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15295, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111615, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59071, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112639, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08522, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v17728, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove157), (EN.Certificate.SharedKeys.v19323, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (EN.Certificate.SharedKeys.v19325, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove159), (EN.Certificate.SharedKeys.v20926, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v19323, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove161), (EN.Certificate.SharedKeys.v26411, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (EN.Certificate.SharedKeys.v26412, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove227), (EN.Certificate.SharedKeys.v30734, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v19325, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove165), (EN.Certificate.SharedKeys.v26412, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (EN.Certificate.SharedKeys.v26414, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove167), (EN.Certificate.SharedKeys.v30735, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v20926, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove169), (EN.Certificate.SharedKeys.v30734, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v30735, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove171), (EN.Certificate.SharedKeys.v37000, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34709, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove173), (EN.Certificate.SharedKeys.v35114, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v35115, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (EN.Certificate.SharedKeys.v35844, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v35114, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove177), (EN.Certificate.SharedKeys.v37474, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37475, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove228), (EN.Certificate.SharedKeys.v37793, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v35115, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove181), (EN.Certificate.SharedKeys.v37475, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37476, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (EN.Certificate.SharedKeys.v37794, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v35844, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove185), (EN.Certificate.SharedKeys.v37793, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37794, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37848, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08518 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-211277) 67108864, #[(⟨6, 1759, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7087, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43887, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111998, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08521, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove229), (EN.Certificate.SharedKeys.v18908, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove189), (EN.Certificate.SharedKeys.v19323, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (EN.Certificate.SharedKeys.v20872, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (EN.Certificate.SharedKeys.v20926, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v25941, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove191), (EN.Certificate.SharedKeys.v26411, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (EN.Certificate.SharedKeys.v30611, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (EN.Certificate.SharedKeys.v30734, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v25942, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove193), (EN.Certificate.SharedKeys.v26412, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (EN.Certificate.SharedKeys.v30613, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove194), (EN.Certificate.SharedKeys.v30735, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v30611, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove195), (EN.Certificate.SharedKeys.v30734, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v36975, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v37000, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34979, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (EN.Certificate.SharedKeys.v35114, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v35738, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35844, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v37419, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (EN.Certificate.SharedKeys.v37474, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37728, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37793, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v37420, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (EN.Certificate.SharedKeys.v37475, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37729, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37794, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v37728, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37793, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37828, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37848, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08518 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-552955) 67108864, #[(⟨6, 1759, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7087, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111614, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112638, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08520, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove229), (EN.Certificate.SharedKeys.v18910, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove205), (EN.Certificate.SharedKeys.v19325, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove159), (EN.Certificate.SharedKeys.v20872, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (EN.Certificate.SharedKeys.v20926, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v25942, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove230), (EN.Certificate.SharedKeys.v26412, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove227), (EN.Certificate.SharedKeys.v30611, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (EN.Certificate.SharedKeys.v30734, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v25944, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove207), (EN.Certificate.SharedKeys.v26414, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove167), (EN.Certificate.SharedKeys.v30613, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove194), (EN.Certificate.SharedKeys.v30735, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v30613, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove208), (EN.Certificate.SharedKeys.v30735, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove171), (EN.Certificate.SharedKeys.v36975, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v37000, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34980, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove209), (EN.Certificate.SharedKeys.v35115, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (EN.Certificate.SharedKeys.v35738, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35844, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v37420, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove231), (EN.Certificate.SharedKeys.v37475, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove228), (EN.Certificate.SharedKeys.v37728, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37793, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v37421, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove211), (EN.Certificate.SharedKeys.v37476, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (EN.Certificate.SharedKeys.v37729, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37794, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v37729, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove212), (EN.Certificate.SharedKeys.v37794, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37828, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37848, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08518 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-211277) 67108864, #[(⟨6, 1759, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7087, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08521, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove229), (EN.Certificate.SharedKeys.v18908, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove189), (EN.Certificate.SharedKeys.v19323, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (EN.Certificate.SharedKeys.v20872, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (EN.Certificate.SharedKeys.v20926, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v25941, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove191), (EN.Certificate.SharedKeys.v26411, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (EN.Certificate.SharedKeys.v30611, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (EN.Certificate.SharedKeys.v30734, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v25942, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove193), (EN.Certificate.SharedKeys.v26412, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (EN.Certificate.SharedKeys.v30613, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove194), (EN.Certificate.SharedKeys.v30735, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v30611, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove195), (EN.Certificate.SharedKeys.v30734, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v36975, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v37000, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34979, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (EN.Certificate.SharedKeys.v35114, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v35738, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35844, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v37419, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (EN.Certificate.SharedKeys.v37474, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37728, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37793, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v37420, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (EN.Certificate.SharedKeys.v37475, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37729, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37794, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v37728, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37793, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37828, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37848, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08518 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-552955) 67108864, #[(⟨6, 1759, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7087, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08520, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove229), (EN.Certificate.SharedKeys.v18910, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove205), (EN.Certificate.SharedKeys.v19325, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove159), (EN.Certificate.SharedKeys.v20872, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (EN.Certificate.SharedKeys.v20926, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v25942, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove230), (EN.Certificate.SharedKeys.v26412, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove227), (EN.Certificate.SharedKeys.v30611, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (EN.Certificate.SharedKeys.v30734, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v25944, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove207), (EN.Certificate.SharedKeys.v26414, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove167), (EN.Certificate.SharedKeys.v30613, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove194), (EN.Certificate.SharedKeys.v30735, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v30613, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove208), (EN.Certificate.SharedKeys.v30735, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove171), (EN.Certificate.SharedKeys.v36975, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v37000, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34980, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove209), (EN.Certificate.SharedKeys.v35115, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (EN.Certificate.SharedKeys.v35738, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35844, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v37420, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove231), (EN.Certificate.SharedKeys.v37475, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove228), (EN.Certificate.SharedKeys.v37728, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37793, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v37421, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove211), (EN.Certificate.SharedKeys.v37476, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (EN.Certificate.SharedKeys.v37729, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37794, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v37729, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove212), (EN.Certificate.SharedKeys.v37794, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37828, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37848, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08518 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2197807) 67108864, #[(⟨6, 1759, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58935, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59071, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59067, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59071, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111998, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111998, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112638, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08519, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v34693, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove218), (EN.Certificate.SharedKeys.v34709, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove173), (EN.Certificate.SharedKeys.v34979, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (EN.Certificate.SharedKeys.v35114, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v34980, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove209), (EN.Certificate.SharedKeys.v35115, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (EN.Certificate.SharedKeys.v35738, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35844, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v34979, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove216), (EN.Certificate.SharedKeys.v35114, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove177), (EN.Certificate.SharedKeys.v37419, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (EN.Certificate.SharedKeys.v37474, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37420, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove231), (EN.Certificate.SharedKeys.v37475, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove228), (EN.Certificate.SharedKeys.v37728, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37793, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v34980, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove219), (EN.Certificate.SharedKeys.v35115, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove181), (EN.Certificate.SharedKeys.v37420, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (EN.Certificate.SharedKeys.v37475, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37421, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove211), (EN.Certificate.SharedKeys.v37476, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (EN.Certificate.SharedKeys.v37729, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37794, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v35738, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove217), (EN.Certificate.SharedKeys.v35844, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove185), (EN.Certificate.SharedKeys.v37728, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37793, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37729, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove212), (EN.Certificate.SharedKeys.v37794, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37828, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37848, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03612 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-160337) 67108864, #[(⟨5, 495, 5, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03615, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove125), (EN.Certificate.SharedKeys.v08527, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v11427, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove127), (EN.Certificate.SharedKeys.v11474, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove128), (EN.Certificate.SharedKeys.v11887, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (EN.Certificate.SharedKeys.v11427, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove130), (EN.Certificate.SharedKeys.v15049, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove131), (EN.Certificate.SharedKeys.v15075, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove224), (EN.Certificate.SharedKeys.v15638, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (EN.Certificate.SharedKeys.v11474, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove134), (EN.Certificate.SharedKeys.v15075, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove135), (EN.Certificate.SharedKeys.v15125, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove136), (EN.Certificate.SharedKeys.v15682, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove137), (EN.Certificate.SharedKeys.v11887, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove138), (EN.Certificate.SharedKeys.v15638, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove139), (EN.Certificate.SharedKeys.v15682, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove140), (EN.Certificate.SharedKeys.v15878, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove242)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03612 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-94167) 67108864, #[(⟨5, 495, 5, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8159, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03614, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove225), (EN.Certificate.SharedKeys.v09222, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove142), (EN.Certificate.SharedKeys.v11427, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove127), (EN.Certificate.SharedKeys.v11529, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove143), (EN.Certificate.SharedKeys.v11887, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (EN.Certificate.SharedKeys.v13626, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove144), (EN.Certificate.SharedKeys.v15049, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove131), (EN.Certificate.SharedKeys.v15129, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove232), (EN.Certificate.SharedKeys.v15638, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (EN.Certificate.SharedKeys.v13726, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove146), (EN.Certificate.SharedKeys.v15075, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove135), (EN.Certificate.SharedKeys.v15200, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove243), (EN.Certificate.SharedKeys.v15682, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove137), (EN.Certificate.SharedKeys.v15129, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove148), (EN.Certificate.SharedKeys.v15638, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove139), (EN.Certificate.SharedKeys.v15799, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove244), (EN.Certificate.SharedKeys.v15878, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove242)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03612 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-5) 67108864, #[(⟨5, 495, 5, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8159, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03613, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove225), (EN.Certificate.SharedKeys.v09350, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove150), (EN.Certificate.SharedKeys.v11474, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove128), (EN.Certificate.SharedKeys.v11529, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove143), (EN.Certificate.SharedKeys.v11887, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (EN.Certificate.SharedKeys.v13726, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove226), (EN.Certificate.SharedKeys.v15075, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove224), (EN.Certificate.SharedKeys.v15129, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove232), (EN.Certificate.SharedKeys.v15638, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (EN.Certificate.SharedKeys.v13824, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove152), (EN.Certificate.SharedKeys.v15125, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove136), (EN.Certificate.SharedKeys.v15200, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove243), (EN.Certificate.SharedKeys.v15682, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove137), (EN.Certificate.SharedKeys.v15200, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove234), (EN.Certificate.SharedKeys.v15682, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove140), (EN.Certificate.SharedKeys.v15799, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove244), (EN.Certificate.SharedKeys.v15878, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove242)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03612 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-94167) 67108864, #[(⟨5, 495, 5, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8159, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03614, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove225), (EN.Certificate.SharedKeys.v09222, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove142), (EN.Certificate.SharedKeys.v11427, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove127), (EN.Certificate.SharedKeys.v11529, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove143), (EN.Certificate.SharedKeys.v11887, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (EN.Certificate.SharedKeys.v13626, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove144), (EN.Certificate.SharedKeys.v15049, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove131), (EN.Certificate.SharedKeys.v15129, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove232), (EN.Certificate.SharedKeys.v15638, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (EN.Certificate.SharedKeys.v13726, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove146), (EN.Certificate.SharedKeys.v15075, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove135), (EN.Certificate.SharedKeys.v15200, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove243), (EN.Certificate.SharedKeys.v15682, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove137), (EN.Certificate.SharedKeys.v15129, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove148), (EN.Certificate.SharedKeys.v15638, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove139), (EN.Certificate.SharedKeys.v15799, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove244), (EN.Certificate.SharedKeys.v15878, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove242)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03612 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-5) 67108864, #[(⟨5, 495, 5, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8159, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03613, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove225), (EN.Certificate.SharedKeys.v09350, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove150), (EN.Certificate.SharedKeys.v11474, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove128), (EN.Certificate.SharedKeys.v11529, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove143), (EN.Certificate.SharedKeys.v11887, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (EN.Certificate.SharedKeys.v13726, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove226), (EN.Certificate.SharedKeys.v15075, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove224), (EN.Certificate.SharedKeys.v15129, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove232), (EN.Certificate.SharedKeys.v15638, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (EN.Certificate.SharedKeys.v13824, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove152), (EN.Certificate.SharedKeys.v15125, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove136), (EN.Certificate.SharedKeys.v15200, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove243), (EN.Certificate.SharedKeys.v15682, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove137), (EN.Certificate.SharedKeys.v15200, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove234), (EN.Certificate.SharedKeys.v15682, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove140), (EN.Certificate.SharedKeys.v15799, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove244), (EN.Certificate.SharedKeys.v15878, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove242)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10128
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10144

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08523 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-496673) 67108864, #[(⟨6, 1759, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15295, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111615, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59071, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112639, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08527, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v17729, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove157), (EN.Certificate.SharedKeys.v19326, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (EN.Certificate.SharedKeys.v19333, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove159), (EN.Certificate.SharedKeys.v20927, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v19326, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove161), (EN.Certificate.SharedKeys.v26415, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (EN.Certificate.SharedKeys.v26419, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove227), (EN.Certificate.SharedKeys.v30737, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v19333, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove165), (EN.Certificate.SharedKeys.v26419, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (EN.Certificate.SharedKeys.v26427, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove167), (EN.Certificate.SharedKeys.v30744, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v20927, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove169), (EN.Certificate.SharedKeys.v30737, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v30744, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove171), (EN.Certificate.SharedKeys.v37006, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34711, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove173), (EN.Certificate.SharedKeys.v35129, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v35134, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (EN.Certificate.SharedKeys.v35857, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v35129, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove177), (EN.Certificate.SharedKeys.v37488, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37491, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove228), (EN.Certificate.SharedKeys.v37810, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v35134, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove181), (EN.Certificate.SharedKeys.v37491, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37494, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (EN.Certificate.SharedKeys.v37814, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v35857, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove185), (EN.Certificate.SharedKeys.v37810, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37814, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37849, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08523 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (416625) 67108864, #[(⟨6, 1759, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7087, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43887, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111998, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08526, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove229), (EN.Certificate.SharedKeys.v18911, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove189), (EN.Certificate.SharedKeys.v19326, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (EN.Certificate.SharedKeys.v20874, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (EN.Certificate.SharedKeys.v20927, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v25945, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove191), (EN.Certificate.SharedKeys.v26415, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (EN.Certificate.SharedKeys.v30615, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (EN.Certificate.SharedKeys.v30737, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v25949, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove193), (EN.Certificate.SharedKeys.v26419, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (EN.Certificate.SharedKeys.v30627, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove194), (EN.Certificate.SharedKeys.v30744, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v30615, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove195), (EN.Certificate.SharedKeys.v30737, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v36981, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v37006, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34994, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (EN.Certificate.SharedKeys.v35129, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v35751, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35857, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v37433, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (EN.Certificate.SharedKeys.v37488, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37745, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37810, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v37436, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (EN.Certificate.SharedKeys.v37491, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37749, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37814, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v37745, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37810, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37829, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37849, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08523 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (8583) 8388608, #[(⟨6, 1759, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7087, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111614, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112638, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08525, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove229), (EN.Certificate.SharedKeys.v18918, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove205), (EN.Certificate.SharedKeys.v19333, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove159), (EN.Certificate.SharedKeys.v20874, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (EN.Certificate.SharedKeys.v20927, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v25949, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove230), (EN.Certificate.SharedKeys.v26419, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove227), (EN.Certificate.SharedKeys.v30615, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (EN.Certificate.SharedKeys.v30737, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v25957, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove207), (EN.Certificate.SharedKeys.v26427, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove167), (EN.Certificate.SharedKeys.v30627, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove194), (EN.Certificate.SharedKeys.v30744, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v30627, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove208), (EN.Certificate.SharedKeys.v30744, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove171), (EN.Certificate.SharedKeys.v36981, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v37006, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34999, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove209), (EN.Certificate.SharedKeys.v35134, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (EN.Certificate.SharedKeys.v35751, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35857, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v37436, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove231), (EN.Certificate.SharedKeys.v37491, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove228), (EN.Certificate.SharedKeys.v37745, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37810, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v37439, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove211), (EN.Certificate.SharedKeys.v37494, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (EN.Certificate.SharedKeys.v37749, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37814, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v37749, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove212), (EN.Certificate.SharedKeys.v37814, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37829, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37849, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08523 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (416625) 67108864, #[(⟨6, 1759, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7087, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08526, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove229), (EN.Certificate.SharedKeys.v18911, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove189), (EN.Certificate.SharedKeys.v19326, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (EN.Certificate.SharedKeys.v20874, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (EN.Certificate.SharedKeys.v20927, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v25945, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove191), (EN.Certificate.SharedKeys.v26415, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (EN.Certificate.SharedKeys.v30615, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (EN.Certificate.SharedKeys.v30737, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v25949, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove193), (EN.Certificate.SharedKeys.v26419, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (EN.Certificate.SharedKeys.v30627, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove194), (EN.Certificate.SharedKeys.v30744, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v30615, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove195), (EN.Certificate.SharedKeys.v30737, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v36981, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v37006, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34994, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (EN.Certificate.SharedKeys.v35129, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v35751, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35857, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v37433, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (EN.Certificate.SharedKeys.v37488, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37745, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37810, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v37436, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (EN.Certificate.SharedKeys.v37491, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37749, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37814, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v37745, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37810, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37829, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37849, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08523 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (8583) 8388608, #[(⟨6, 1759, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7087, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08525, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove229), (EN.Certificate.SharedKeys.v18918, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove205), (EN.Certificate.SharedKeys.v19333, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove159), (EN.Certificate.SharedKeys.v20874, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (EN.Certificate.SharedKeys.v20927, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v25949, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove230), (EN.Certificate.SharedKeys.v26419, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove227), (EN.Certificate.SharedKeys.v30615, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (EN.Certificate.SharedKeys.v30737, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v25957, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove207), (EN.Certificate.SharedKeys.v26427, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove167), (EN.Certificate.SharedKeys.v30627, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove194), (EN.Certificate.SharedKeys.v30744, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v30627, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove208), (EN.Certificate.SharedKeys.v30744, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove171), (EN.Certificate.SharedKeys.v36981, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v37006, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34999, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove209), (EN.Certificate.SharedKeys.v35134, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (EN.Certificate.SharedKeys.v35751, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35857, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v37436, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove231), (EN.Certificate.SharedKeys.v37491, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove228), (EN.Certificate.SharedKeys.v37745, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37810, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v37439, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove211), (EN.Certificate.SharedKeys.v37494, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (EN.Certificate.SharedKeys.v37749, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37814, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v37749, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove212), (EN.Certificate.SharedKeys.v37814, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37829, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37849, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08523 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-388661) 33554432, #[(⟨6, 1759, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58935, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59071, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59067, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59071, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111998, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111998, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112638, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08524, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v34695, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove218), (EN.Certificate.SharedKeys.v34711, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove173), (EN.Certificate.SharedKeys.v34994, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (EN.Certificate.SharedKeys.v35129, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v34999, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove209), (EN.Certificate.SharedKeys.v35134, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (EN.Certificate.SharedKeys.v35751, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35857, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v34994, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove216), (EN.Certificate.SharedKeys.v35129, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove177), (EN.Certificate.SharedKeys.v37433, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (EN.Certificate.SharedKeys.v37488, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37436, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove231), (EN.Certificate.SharedKeys.v37491, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove228), (EN.Certificate.SharedKeys.v37745, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37810, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v34999, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove219), (EN.Certificate.SharedKeys.v35134, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove181), (EN.Certificate.SharedKeys.v37436, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (EN.Certificate.SharedKeys.v37491, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37439, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove211), (EN.Certificate.SharedKeys.v37494, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (EN.Certificate.SharedKeys.v37749, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37814, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v35751, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove217), (EN.Certificate.SharedKeys.v35857, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove185), (EN.Certificate.SharedKeys.v37745, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37810, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37749, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove212), (EN.Certificate.SharedKeys.v37814, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37829, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37849, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03627 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-618437) 67108864, #[(⟨5, 495, 5, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 7, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 10, 11, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03631, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove125), (EN.Certificate.SharedKeys.v08533, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v11433, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove127), (EN.Certificate.SharedKeys.v11480, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove128), (EN.Certificate.SharedKeys.v11893, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (EN.Certificate.SharedKeys.v11447, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove130), (EN.Certificate.SharedKeys.v15056, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove131), (EN.Certificate.SharedKeys.v15101, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove224), (EN.Certificate.SharedKeys.v15651, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (EN.Certificate.SharedKeys.v11447, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove134), (EN.Certificate.SharedKeys.v15056, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove135), (EN.Certificate.SharedKeys.v15101, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove245), (EN.Certificate.SharedKeys.v15651, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove137), (EN.Certificate.SharedKeys.v11898, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove138), (EN.Certificate.SharedKeys.v15657, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove139), (EN.Certificate.SharedKeys.v15687, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove140), (EN.Certificate.SharedKeys.v15883, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove242)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03627 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-136933) 16777216, #[(⟨5, 495, 5, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7103, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8159, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 11, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03630, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove125), (EN.Certificate.SharedKeys.v09228, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove142), (EN.Certificate.SharedKeys.v11433, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove127), (EN.Certificate.SharedKeys.v11535, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove143), (EN.Certificate.SharedKeys.v11893, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (EN.Certificate.SharedKeys.v13639, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove144), (EN.Certificate.SharedKeys.v15056, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove131), (EN.Certificate.SharedKeys.v15141, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove232), (EN.Certificate.SharedKeys.v15651, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (EN.Certificate.SharedKeys.v13639, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove146), (EN.Certificate.SharedKeys.v15056, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove135), (EN.Certificate.SharedKeys.v15141, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove243), (EN.Certificate.SharedKeys.v15651, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove137), (EN.Certificate.SharedKeys.v15155, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove148), (EN.Certificate.SharedKeys.v15657, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove139), (EN.Certificate.SharedKeys.v15803, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove244), (EN.Certificate.SharedKeys.v15883, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove242)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03627 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1513797) 67108864, #[(⟨5, 495, 5, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 6, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7103, 7, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8159, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 8, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 11, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03629, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove125), (EN.Certificate.SharedKeys.v09356, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove150), (EN.Certificate.SharedKeys.v11480, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove128), (EN.Certificate.SharedKeys.v11535, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove143), (EN.Certificate.SharedKeys.v11893, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (EN.Certificate.SharedKeys.v13766, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove226), (EN.Certificate.SharedKeys.v15101, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove224), (EN.Certificate.SharedKeys.v15141, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove232), (EN.Certificate.SharedKeys.v15651, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (EN.Certificate.SharedKeys.v13766, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove246), (EN.Certificate.SharedKeys.v15101, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove245), (EN.Certificate.SharedKeys.v15141, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove243), (EN.Certificate.SharedKeys.v15651, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove137), (EN.Certificate.SharedKeys.v15212, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove234), (EN.Certificate.SharedKeys.v15687, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove140), (EN.Certificate.SharedKeys.v15803, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove244), (EN.Certificate.SharedKeys.v15883, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove242)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03627 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-67241) 67108864, #[(⟨5, 495, 5, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 8, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 11, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03628, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove154), (EN.Certificate.SharedKeys.v09263, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove155), (EN.Certificate.SharedKeys.v11447, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove130), (EN.Certificate.SharedKeys.v13639, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove144), (EN.Certificate.SharedKeys.v15056, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove131), (EN.Certificate.SharedKeys.v13766, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove226), (EN.Certificate.SharedKeys.v15101, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove224), (EN.Certificate.SharedKeys.v15141, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove232), (EN.Certificate.SharedKeys.v15651, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (EN.Certificate.SharedKeys.v11549, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove156), (EN.Certificate.SharedKeys.v11898, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove138), (EN.Certificate.SharedKeys.v15155, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove148), (EN.Certificate.SharedKeys.v15657, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove139), (EN.Certificate.SharedKeys.v15212, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove234), (EN.Certificate.SharedKeys.v15687, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove140), (EN.Certificate.SharedKeys.v15803, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove244), (EN.Certificate.SharedKeys.v15883, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove242)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-67241) 67108864, #[(⟨5, 495, 5, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 8, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 11, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08528 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2770141) 67108864, #[(⟨6, 1759, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15295, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08533, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v17730, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove157), (EN.Certificate.SharedKeys.v19327, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (EN.Certificate.SharedKeys.v19334, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove159), (EN.Certificate.SharedKeys.v20928, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v19329, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove161), (EN.Certificate.SharedKeys.v26416, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (EN.Certificate.SharedKeys.v26423, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove227), (EN.Certificate.SharedKeys.v30739, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v19329, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove165), (EN.Certificate.SharedKeys.v26416, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (EN.Certificate.SharedKeys.v26423, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove247), (EN.Certificate.SharedKeys.v30739, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v20929, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove169), (EN.Certificate.SharedKeys.v30740, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v30745, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove171), (EN.Certificate.SharedKeys.v37007, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34712, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove173), (EN.Certificate.SharedKeys.v35130, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v35135, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (EN.Certificate.SharedKeys.v35858, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v35131, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove177), (EN.Certificate.SharedKeys.v37489, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37493, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove228), (EN.Certificate.SharedKeys.v37811, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v35131, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove181), (EN.Certificate.SharedKeys.v37489, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37493, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove248), (EN.Certificate.SharedKeys.v37811, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v35859, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove185), (EN.Certificate.SharedKeys.v37812, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37815, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37850, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08528 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (431021) 67108864, #[(⟨6, 1759, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08532, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v18912, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove189), (EN.Certificate.SharedKeys.v19327, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (EN.Certificate.SharedKeys.v20875, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (EN.Certificate.SharedKeys.v20928, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v25946, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove191), (EN.Certificate.SharedKeys.v26416, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (EN.Certificate.SharedKeys.v30617, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (EN.Certificate.SharedKeys.v30739, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v25946, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove193), (EN.Certificate.SharedKeys.v26416, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (EN.Certificate.SharedKeys.v30617, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove194), (EN.Certificate.SharedKeys.v30739, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v30618, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove195), (EN.Certificate.SharedKeys.v30740, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v36982, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v37007, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34995, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (EN.Certificate.SharedKeys.v35130, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v35752, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35858, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v37434, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (EN.Certificate.SharedKeys.v37489, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37746, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37811, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v37434, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (EN.Certificate.SharedKeys.v37489, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37746, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37811, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v37747, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37812, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37830, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37850, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08528 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (254233) 67108864, #[(⟨6, 1759, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7087, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08531, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v18919, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove205), (EN.Certificate.SharedKeys.v19334, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove159), (EN.Certificate.SharedKeys.v20875, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (EN.Certificate.SharedKeys.v20928, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v25953, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove230), (EN.Certificate.SharedKeys.v26423, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove227), (EN.Certificate.SharedKeys.v30617, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (EN.Certificate.SharedKeys.v30739, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v25953, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove249), (EN.Certificate.SharedKeys.v26423, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove247), (EN.Certificate.SharedKeys.v30617, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove194), (EN.Certificate.SharedKeys.v30739, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v30628, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove208), (EN.Certificate.SharedKeys.v30745, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove171), (EN.Certificate.SharedKeys.v36982, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v37007, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v35000, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove209), (EN.Certificate.SharedKeys.v35135, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (EN.Certificate.SharedKeys.v35752, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35858, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v37438, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove231), (EN.Certificate.SharedKeys.v37493, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove228), (EN.Certificate.SharedKeys.v37746, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37811, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v37438, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove250), (EN.Certificate.SharedKeys.v37493, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove248), (EN.Certificate.SharedKeys.v37746, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37811, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v37750, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove212), (EN.Certificate.SharedKeys.v37815, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37830, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37850, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08528 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (9035) 33554432, #[(⟨6, 1759, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7087, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08530, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove213), (EN.Certificate.SharedKeys.v18914, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove214), (EN.Certificate.SharedKeys.v19329, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove161), (EN.Certificate.SharedKeys.v25946, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove191), (EN.Certificate.SharedKeys.v26416, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (EN.Certificate.SharedKeys.v25953, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove230), (EN.Certificate.SharedKeys.v26423, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove227), (EN.Certificate.SharedKeys.v30617, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (EN.Certificate.SharedKeys.v30739, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v20877, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove215), (EN.Certificate.SharedKeys.v20929, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove169), (EN.Certificate.SharedKeys.v30618, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove195), (EN.Certificate.SharedKeys.v30740, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v30628, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove208), (EN.Certificate.SharedKeys.v30745, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove171), (EN.Certificate.SharedKeys.v36982, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v37007, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34996, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove216), (EN.Certificate.SharedKeys.v35131, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove177), (EN.Certificate.SharedKeys.v37434, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (EN.Certificate.SharedKeys.v37489, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37438, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove231), (EN.Certificate.SharedKeys.v37493, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove228), (EN.Certificate.SharedKeys.v37746, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37811, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v35753, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove217), (EN.Certificate.SharedKeys.v35859, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove185), (EN.Certificate.SharedKeys.v37747, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37812, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37750, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove212), (EN.Certificate.SharedKeys.v37815, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37830, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37850, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (9035) 33554432, #[(⟨6, 1759, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7087, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows10144
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10160

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08528 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-326163) 16777216, #[(⟨6, 1759, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58935, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59071, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111998, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111998, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08529, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v34696, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove218), (EN.Certificate.SharedKeys.v34712, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove173), (EN.Certificate.SharedKeys.v34995, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (EN.Certificate.SharedKeys.v35130, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v35000, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove209), (EN.Certificate.SharedKeys.v35135, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (EN.Certificate.SharedKeys.v35752, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35858, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v34996, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove216), (EN.Certificate.SharedKeys.v35131, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove177), (EN.Certificate.SharedKeys.v37434, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (EN.Certificate.SharedKeys.v37489, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37438, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove231), (EN.Certificate.SharedKeys.v37493, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove228), (EN.Certificate.SharedKeys.v37746, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37811, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v34996, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove219), (EN.Certificate.SharedKeys.v35131, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove181), (EN.Certificate.SharedKeys.v37434, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (EN.Certificate.SharedKeys.v37489, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37438, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove250), (EN.Certificate.SharedKeys.v37493, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove248), (EN.Certificate.SharedKeys.v37746, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37811, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v35753, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove217), (EN.Certificate.SharedKeys.v35859, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove185), (EN.Certificate.SharedKeys.v37747, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37812, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37750, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove212), (EN.Certificate.SharedKeys.v37815, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37830, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37850, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (2, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03638 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (13501) 33554432, #[(⟨5, 495, 5, 8, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 8, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 4063, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 11, #[1, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 15871, 10, 13, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03640, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove125), (EN.Certificate.SharedKeys.v08537, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v11454, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove127), (EN.Certificate.SharedKeys.v11454, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove251), (EN.Certificate.SharedKeys.v11903, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (EN.Certificate.SharedKeys.v11454, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove130), (EN.Certificate.SharedKeys.v15068, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove131), (EN.Certificate.SharedKeys.v15087, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove132), (EN.Certificate.SharedKeys.v15669, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (EN.Certificate.SharedKeys.v11454, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove252), (EN.Certificate.SharedKeys.v15087, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove135), (EN.Certificate.SharedKeys.v15068, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove136), (EN.Certificate.SharedKeys.v15669, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove253), (EN.Certificate.SharedKeys.v11903, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove138), (EN.Certificate.SharedKeys.v15669, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove139), (EN.Certificate.SharedKeys.v15669, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove254), (EN.Certificate.SharedKeys.v15886, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove242)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (2, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03638 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-383553) 33554432, #[(⟨5, 495, 5, 8, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 8, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -3), (⟨6, 8159, 6, 11, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 6011, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 13, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03639, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove255), (EN.Certificate.SharedKeys.v09270, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove142), (EN.Certificate.SharedKeys.v11454, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove127), (EN.Certificate.SharedKeys.v11554, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove143), (EN.Certificate.SharedKeys.v11903, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (EN.Certificate.SharedKeys.v13659, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove144), (EN.Certificate.SharedKeys.v15068, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove131), (EN.Certificate.SharedKeys.v15165, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove232), (EN.Certificate.SharedKeys.v15669, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (EN.Certificate.SharedKeys.v13739, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove146), (EN.Certificate.SharedKeys.v15087, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove135), (EN.Certificate.SharedKeys.v15165, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove256), (EN.Certificate.SharedKeys.v15669, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove253), (EN.Certificate.SharedKeys.v15165, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove148), (EN.Certificate.SharedKeys.v15669, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove139), (EN.Certificate.SharedKeys.v15813, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove244), (EN.Certificate.SharedKeys.v15886, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove242)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (2, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03638 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-383553) 33554432, #[(⟨5, 495, 5, 8, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 8, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -3), (⟨6, 8159, 6, 11, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 6011, 0, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 13, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03639, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove255), (EN.Certificate.SharedKeys.v09270, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove142), (EN.Certificate.SharedKeys.v11454, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove127), (EN.Certificate.SharedKeys.v11554, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove143), (EN.Certificate.SharedKeys.v11903, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (EN.Certificate.SharedKeys.v13659, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove144), (EN.Certificate.SharedKeys.v15068, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove131), (EN.Certificate.SharedKeys.v15165, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove232), (EN.Certificate.SharedKeys.v15669, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (EN.Certificate.SharedKeys.v13739, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove146), (EN.Certificate.SharedKeys.v15087, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove135), (EN.Certificate.SharedKeys.v15165, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove256), (EN.Certificate.SharedKeys.v15669, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove253), (EN.Certificate.SharedKeys.v15165, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove148), (EN.Certificate.SharedKeys.v15669, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove139), (EN.Certificate.SharedKeys.v15813, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove244), (EN.Certificate.SharedKeys.v15886, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove242)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (2, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03638 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-383553) 33554432, #[(⟨5, 495, 5, 8, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 8, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -3), (⟨6, 8159, 6, 11, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 2046, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 13, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03639, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove255), (EN.Certificate.SharedKeys.v09270, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove142), (EN.Certificate.SharedKeys.v11454, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove127), (EN.Certificate.SharedKeys.v11554, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove143), (EN.Certificate.SharedKeys.v11903, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (EN.Certificate.SharedKeys.v13659, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove144), (EN.Certificate.SharedKeys.v15068, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove131), (EN.Certificate.SharedKeys.v15165, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove232), (EN.Certificate.SharedKeys.v15669, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (EN.Certificate.SharedKeys.v13739, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove146), (EN.Certificate.SharedKeys.v15087, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove135), (EN.Certificate.SharedKeys.v15165, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove256), (EN.Certificate.SharedKeys.v15669, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove253), (EN.Certificate.SharedKeys.v15165, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove148), (EN.Certificate.SharedKeys.v15669, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove139), (EN.Certificate.SharedKeys.v15813, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove244), (EN.Certificate.SharedKeys.v15886, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove242)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (2, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03638 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-383553) 33554432, #[(⟨5, 495, 5, 8, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 8, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -3), (⟨6, 8159, 6, 11, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 2046, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 13, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03639, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove255), (EN.Certificate.SharedKeys.v09270, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove142), (EN.Certificate.SharedKeys.v11454, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove127), (EN.Certificate.SharedKeys.v11554, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove143), (EN.Certificate.SharedKeys.v11903, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (EN.Certificate.SharedKeys.v13659, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove144), (EN.Certificate.SharedKeys.v15068, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove131), (EN.Certificate.SharedKeys.v15165, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove232), (EN.Certificate.SharedKeys.v15669, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (EN.Certificate.SharedKeys.v13739, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove146), (EN.Certificate.SharedKeys.v15087, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove135), (EN.Certificate.SharedKeys.v15165, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove256), (EN.Certificate.SharedKeys.v15669, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove253), (EN.Certificate.SharedKeys.v15165, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove148), (EN.Certificate.SharedKeys.v15669, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove139), (EN.Certificate.SharedKeys.v15813, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove244), (EN.Certificate.SharedKeys.v15886, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove242)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08534 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-525759) 67108864, #[(⟨6, 1759, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 15295, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 111615, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 61119, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 112639, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08537, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v17731, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove157), (EN.Certificate.SharedKeys.v19330, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (EN.Certificate.SharedKeys.v19330, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove257), (EN.Certificate.SharedKeys.v20930, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v19330, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove161), (EN.Certificate.SharedKeys.v26418, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (EN.Certificate.SharedKeys.v26421, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove163), (EN.Certificate.SharedKeys.v30742, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v19330, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove258), (EN.Certificate.SharedKeys.v26421, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (EN.Certificate.SharedKeys.v26418, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove167), (EN.Certificate.SharedKeys.v30742, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove259), (EN.Certificate.SharedKeys.v20930, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove169), (EN.Certificate.SharedKeys.v30742, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v30742, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove260), (EN.Certificate.SharedKeys.v37008, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34713, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove173), (EN.Certificate.SharedKeys.v35132, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v35132, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove261), (EN.Certificate.SharedKeys.v35860, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v35132, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove177), (EN.Certificate.SharedKeys.v37490, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37492, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove179), (EN.Certificate.SharedKeys.v37813, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v35132, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove262), (EN.Certificate.SharedKeys.v37492, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37490, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (EN.Certificate.SharedKeys.v37813, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove263), (EN.Certificate.SharedKeys.v35860, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove185), (EN.Certificate.SharedKeys.v37813, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37813, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove264), (EN.Certificate.SharedKeys.v37851, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08534 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (183103) 67108864, #[(⟨6, 1759, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7087, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48063, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 43887, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 112127, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 111998, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08536, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove241), (EN.Certificate.SharedKeys.v18915, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove189), (EN.Certificate.SharedKeys.v19330, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (EN.Certificate.SharedKeys.v20878, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (EN.Certificate.SharedKeys.v20930, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v25948, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove191), (EN.Certificate.SharedKeys.v26418, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (EN.Certificate.SharedKeys.v30620, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (EN.Certificate.SharedKeys.v30742, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v25951, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove193), (EN.Certificate.SharedKeys.v26421, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (EN.Certificate.SharedKeys.v30620, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove265), (EN.Certificate.SharedKeys.v30742, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove259), (EN.Certificate.SharedKeys.v30620, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove195), (EN.Certificate.SharedKeys.v30742, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v36983, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v37008, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34997, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (EN.Certificate.SharedKeys.v35132, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v35754, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35860, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v37435, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (EN.Certificate.SharedKeys.v37490, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37748, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37813, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v37437, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (EN.Certificate.SharedKeys.v37492, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37748, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove266), (EN.Certificate.SharedKeys.v37813, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove263), (EN.Certificate.SharedKeys.v37748, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37813, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37831, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37851, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08534 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (183103) 67108864, #[(⟨6, 1759, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7087, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48063, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 43887, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 112127, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 111998, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08536, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove241), (EN.Certificate.SharedKeys.v18915, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove189), (EN.Certificate.SharedKeys.v19330, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (EN.Certificate.SharedKeys.v20878, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (EN.Certificate.SharedKeys.v20930, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v25948, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove191), (EN.Certificate.SharedKeys.v26418, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (EN.Certificate.SharedKeys.v30620, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (EN.Certificate.SharedKeys.v30742, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v25951, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove193), (EN.Certificate.SharedKeys.v26421, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (EN.Certificate.SharedKeys.v30620, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove265), (EN.Certificate.SharedKeys.v30742, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove259), (EN.Certificate.SharedKeys.v30620, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove195), (EN.Certificate.SharedKeys.v30742, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v36983, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v37008, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34997, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (EN.Certificate.SharedKeys.v35132, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v35754, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35860, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v37435, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (EN.Certificate.SharedKeys.v37490, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37748, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37813, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v37437, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (EN.Certificate.SharedKeys.v37492, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37748, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove266), (EN.Certificate.SharedKeys.v37813, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove263), (EN.Certificate.SharedKeys.v37748, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37813, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37831, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37851, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08534 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (183103) 67108864, #[(⟨6, 1759, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7087, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48063, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15279, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 112127, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 61115, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08536, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove241), (EN.Certificate.SharedKeys.v18915, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove189), (EN.Certificate.SharedKeys.v19330, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (EN.Certificate.SharedKeys.v20878, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (EN.Certificate.SharedKeys.v20930, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v25948, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove191), (EN.Certificate.SharedKeys.v26418, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (EN.Certificate.SharedKeys.v30620, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (EN.Certificate.SharedKeys.v30742, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v25951, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove193), (EN.Certificate.SharedKeys.v26421, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (EN.Certificate.SharedKeys.v30620, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove265), (EN.Certificate.SharedKeys.v30742, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove259), (EN.Certificate.SharedKeys.v30620, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove195), (EN.Certificate.SharedKeys.v30742, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v36983, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v37008, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34997, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (EN.Certificate.SharedKeys.v35132, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v35754, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35860, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v37435, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (EN.Certificate.SharedKeys.v37490, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37748, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37813, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v37437, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (EN.Certificate.SharedKeys.v37492, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37748, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove266), (EN.Certificate.SharedKeys.v37813, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove263), (EN.Certificate.SharedKeys.v37748, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37813, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37831, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37851, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08534 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (183103) 67108864, #[(⟨6, 1759, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7087, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48063, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15279, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 112127, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 61115, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08536, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove241), (EN.Certificate.SharedKeys.v18915, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove189), (EN.Certificate.SharedKeys.v19330, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (EN.Certificate.SharedKeys.v20878, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (EN.Certificate.SharedKeys.v20930, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v25948, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove191), (EN.Certificate.SharedKeys.v26418, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (EN.Certificate.SharedKeys.v30620, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (EN.Certificate.SharedKeys.v30742, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v25951, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove193), (EN.Certificate.SharedKeys.v26421, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (EN.Certificate.SharedKeys.v30620, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove265), (EN.Certificate.SharedKeys.v30742, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove259), (EN.Certificate.SharedKeys.v30620, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove195), (EN.Certificate.SharedKeys.v30742, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v36983, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v37008, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34997, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (EN.Certificate.SharedKeys.v35132, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v35754, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35860, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v37435, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (EN.Certificate.SharedKeys.v37490, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37748, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37813, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v37437, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (EN.Certificate.SharedKeys.v37492, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37748, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove266), (EN.Certificate.SharedKeys.v37813, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove263), (EN.Certificate.SharedKeys.v37748, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37813, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37831, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37851, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08534 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-590311) 33554432, #[(⟨6, 1759, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58935, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 59071, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 61115, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111998, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111998, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 112127, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 112638, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08535, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v34697, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove218), (EN.Certificate.SharedKeys.v34713, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove173), (EN.Certificate.SharedKeys.v34997, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (EN.Certificate.SharedKeys.v35132, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v34997, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove267), (EN.Certificate.SharedKeys.v35132, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove261), (EN.Certificate.SharedKeys.v35754, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35860, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v34997, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove216), (EN.Certificate.SharedKeys.v35132, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove177), (EN.Certificate.SharedKeys.v37435, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (EN.Certificate.SharedKeys.v37490, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37437, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove210), (EN.Certificate.SharedKeys.v37492, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove179), (EN.Certificate.SharedKeys.v37748, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37813, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v34997, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove268), (EN.Certificate.SharedKeys.v35132, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove262), (EN.Certificate.SharedKeys.v37437, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (EN.Certificate.SharedKeys.v37492, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37435, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove211), (EN.Certificate.SharedKeys.v37490, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (EN.Certificate.SharedKeys.v37748, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove266), (EN.Certificate.SharedKeys.v37813, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove263), (EN.Certificate.SharedKeys.v35754, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove217), (EN.Certificate.SharedKeys.v35860, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove185), (EN.Certificate.SharedKeys.v37748, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37813, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37748, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove269), (EN.Certificate.SharedKeys.v37813, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove264), (EN.Certificate.SharedKeys.v37831, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37851, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02150 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1251613) 33554432, #[(⟨5, 187, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1780, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2013, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02151, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove270), (EN.Certificate.SharedKeys.v08543, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove271), (EN.Certificate.SharedKeys.v12339, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove272), (EN.Certificate.SharedKeys.v10034, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove273), (EN.Certificate.SharedKeys.v12711, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove274), (EN.Certificate.SharedKeys.v10034, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove275), (EN.Certificate.SharedKeys.v12711, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove276), (EN.Certificate.SharedKeys.v11069, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove277), (EN.Certificate.SharedKeys.v13444, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove278), (EN.Certificate.SharedKeys.v12797, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove279), (EN.Certificate.SharedKeys.v12930, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove280), (EN.Certificate.SharedKeys.v13567, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove281), (EN.Certificate.SharedKeys.v13770, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove282), (EN.Certificate.SharedKeys.v13567, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove283), (EN.Certificate.SharedKeys.v13770, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove284), (EN.Certificate.SharedKeys.v14007, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove285), (EN.Certificate.SharedKeys.v14283, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove286)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02150 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-137899) 67108864, #[(⟨5, 187, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 3, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 695, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02156, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove287), (EN.Certificate.SharedKeys.v05390, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove288), (EN.Certificate.SharedKeys.v06551, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove289), (EN.Certificate.SharedKeys.v07561, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove290), (EN.Certificate.SharedKeys.v09003, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove291), (EN.Certificate.SharedKeys.v08762, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove292), (EN.Certificate.SharedKeys.v09273, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove293), (EN.Certificate.SharedKeys.v12063, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove294), (EN.Certificate.SharedKeys.v12182, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove295), (EN.Certificate.SharedKeys.v10034, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove273), (EN.Certificate.SharedKeys.v12711, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove274), (EN.Certificate.SharedKeys.v11069, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove277), (EN.Certificate.SharedKeys.v13444, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove278), (EN.Certificate.SharedKeys.v13567, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove281), (EN.Certificate.SharedKeys.v13770, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove282), (EN.Certificate.SharedKeys.v14007, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove285), (EN.Certificate.SharedKeys.v14283, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove286)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-137899) 67108864, #[(⟨5, 187, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 3, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 695, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02150 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-58669) 8388608, #[(⟨5, 187, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 635, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1783, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02161, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove270), (EN.Certificate.SharedKeys.v04598, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove296), (EN.Certificate.SharedKeys.v06551, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove289), (EN.Certificate.SharedKeys.v06551, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove297), (EN.Certificate.SharedKeys.v09003, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove291), (EN.Certificate.SharedKeys.v06742, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove298), (EN.Certificate.SharedKeys.v09273, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove293), (EN.Certificate.SharedKeys.v09273, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove299), (EN.Certificate.SharedKeys.v12182, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove295), (EN.Certificate.SharedKeys.v12339, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove272), (EN.Certificate.SharedKeys.v12711, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove274), (EN.Certificate.SharedKeys.v12711, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove276), (EN.Certificate.SharedKeys.v13444, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove278), (EN.Certificate.SharedKeys.v12930, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove280), (EN.Certificate.SharedKeys.v13770, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove282), (EN.Certificate.SharedKeys.v13770, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove284), (EN.Certificate.SharedKeys.v14283, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove286)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10160
end
