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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows09792
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P006
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P057
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows09792

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08296 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (352525) 33554432, #[(⟨6, 1749, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6892, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48053, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7862, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111988, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111991, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08298, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove0), (EN.Certificate.SharedKeys.v18464, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove1), (EN.Certificate.SharedKeys.v19140, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove2), (EN.Certificate.SharedKeys.v20040, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove3), (EN.Certificate.SharedKeys.v20844, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove4), (EN.Certificate.SharedKeys.v25777, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove5), (EN.Certificate.SharedKeys.v26210, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove6), (EN.Certificate.SharedKeys.v28145, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove7), (EN.Certificate.SharedKeys.v30348, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove8), (EN.Certificate.SharedKeys.v25864, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove9), (EN.Certificate.SharedKeys.v26315, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove10), (EN.Certificate.SharedKeys.v30445, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove11), (EN.Certificate.SharedKeys.v30570, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove12), (EN.Certificate.SharedKeys.v30445, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove13), (EN.Certificate.SharedKeys.v30570, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove14), (EN.Certificate.SharedKeys.v36810, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove15), (EN.Certificate.SharedKeys.v36856, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove16), (EN.Certificate.SharedKeys.v28463, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove17), (EN.Certificate.SharedKeys.v32621, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove18), (EN.Certificate.SharedKeys.v29718, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove19), (EN.Certificate.SharedKeys.v33182, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove20), (EN.Certificate.SharedKeys.v37043, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove21), (EN.Certificate.SharedKeys.v37085, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove22), (EN.Certificate.SharedKeys.v37107, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove23), (EN.Certificate.SharedKeys.v37195, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove24), (EN.Certificate.SharedKeys.v37220, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove25), (EN.Certificate.SharedKeys.v37245, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove26), (EN.Certificate.SharedKeys.v37306, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove27), (EN.Certificate.SharedKeys.v37384, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove28), (EN.Certificate.SharedKeys.v37306, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove29), (EN.Certificate.SharedKeys.v37384, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove30), (EN.Certificate.SharedKeys.v37433, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove31), (EN.Certificate.SharedKeys.v37488, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08296 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-544851) 67108864, #[(⟨6, 1749, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 43888, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48756, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59065, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111981, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111982, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111983, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111988, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111991, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111998, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08297, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove0), (EN.Certificate.SharedKeys.v25969, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove33), (EN.Certificate.SharedKeys.v32065, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove34), (EN.Certificate.SharedKeys.v27610, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove35), (EN.Certificate.SharedKeys.v32229, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove36), (EN.Certificate.SharedKeys.v28463, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove17), (EN.Certificate.SharedKeys.v32621, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove18), (EN.Certificate.SharedKeys.v29718, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove19), (EN.Certificate.SharedKeys.v33182, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove20), (EN.Certificate.SharedKeys.v27610, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove37), (EN.Certificate.SharedKeys.v32229, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove38), (EN.Certificate.SharedKeys.v34905, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove39), (EN.Certificate.SharedKeys.v37030, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove40), (EN.Certificate.SharedKeys.v37043, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove21), (EN.Certificate.SharedKeys.v37085, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove22), (EN.Certificate.SharedKeys.v37107, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove23), (EN.Certificate.SharedKeys.v37195, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove24), (EN.Certificate.SharedKeys.v28463, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove41), (EN.Certificate.SharedKeys.v32621, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove42), (EN.Certificate.SharedKeys.v37043, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove43), (EN.Certificate.SharedKeys.v37085, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove44), (EN.Certificate.SharedKeys.v37220, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove25), (EN.Certificate.SharedKeys.v37245, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove26), (EN.Certificate.SharedKeys.v37306, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove27), (EN.Certificate.SharedKeys.v37384, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove28), (EN.Certificate.SharedKeys.v29718, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove45), (EN.Certificate.SharedKeys.v33182, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove46), (EN.Certificate.SharedKeys.v37107, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove47), (EN.Certificate.SharedKeys.v37195, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove48), (EN.Certificate.SharedKeys.v37306, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove29), (EN.Certificate.SharedKeys.v37384, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove30), (EN.Certificate.SharedKeys.v37433, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove31), (EN.Certificate.SharedKeys.v37488, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02566 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-983145) 67108864, #[(⟨5, 221, 0, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 0, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1749, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02567, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove49), (EN.Certificate.SharedKeys.v08307, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove50), (EN.Certificate.SharedKeys.v09867, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove51), (EN.Certificate.SharedKeys.v09895, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove52), (EN.Certificate.SharedKeys.v13043, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove53), (EN.Certificate.SharedKeys.v10384, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove54), (EN.Certificate.SharedKeys.v11132, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove55), (EN.Certificate.SharedKeys.v13474, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove56), (EN.Certificate.SharedKeys.v13848, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove57), (EN.Certificate.SharedKeys.v10297, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove58), (EN.Certificate.SharedKeys.v13481, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove59), (EN.Certificate.SharedKeys.v11139, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove60), (EN.Certificate.SharedKeys.v13855, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove61), (EN.Certificate.SharedKeys.v14661, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove62), (EN.Certificate.SharedKeys.v14736, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove63), (EN.Certificate.SharedKeys.v14761, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove64), (EN.Certificate.SharedKeys.v15051, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove65)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02566 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (3607) 524288, #[(⟨5, 221, 0, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 0, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02581, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove49), (EN.Certificate.SharedKeys.v05499, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove66), (EN.Certificate.SharedKeys.v07632, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove67), (EN.Certificate.SharedKeys.v07726, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove68), (EN.Certificate.SharedKeys.v10426, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove69), (EN.Certificate.SharedKeys.v09620, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove70), (EN.Certificate.SharedKeys.v10440, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove71), (EN.Certificate.SharedKeys.v12837, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove72), (EN.Certificate.SharedKeys.v13636, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove73), (EN.Certificate.SharedKeys.v09867, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove51), (EN.Certificate.SharedKeys.v13043, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove53), (EN.Certificate.SharedKeys.v11132, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove55), (EN.Certificate.SharedKeys.v13848, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove57), (EN.Certificate.SharedKeys.v13481, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove59), (EN.Certificate.SharedKeys.v13855, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove61), (EN.Certificate.SharedKeys.v14736, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove63), (EN.Certificate.SharedKeys.v15051, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove65)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02566 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1074667) 67108864, #[(⟨5, 221, 0, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 0, 2, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 762, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02572, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove49), (EN.Certificate.SharedKeys.v06350, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove74), (EN.Certificate.SharedKeys.v07726, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove68), (EN.Certificate.SharedKeys.v09639, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove75), (EN.Certificate.SharedKeys.v10426, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove69), (EN.Certificate.SharedKeys.v12522, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove76), (EN.Certificate.SharedKeys.v12837, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove72), (EN.Certificate.SharedKeys.v12850, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove77), (EN.Certificate.SharedKeys.v13636, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove73), (EN.Certificate.SharedKeys.v10384, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove54), (EN.Certificate.SharedKeys.v11132, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove55), (EN.Certificate.SharedKeys.v13474, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove56), (EN.Certificate.SharedKeys.v13848, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove57), (EN.Certificate.SharedKeys.v14661, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove62), (EN.Certificate.SharedKeys.v14736, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove63), (EN.Certificate.SharedKeys.v14761, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove64), (EN.Certificate.SharedKeys.v15051, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove65)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02566 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (994895) 67108864, #[(⟨5, 221, 0, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 0, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 701, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02576, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove49), (EN.Certificate.SharedKeys.v05520, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove78), (EN.Certificate.SharedKeys.v07632, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove67), (EN.Certificate.SharedKeys.v09639, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove75), (EN.Certificate.SharedKeys.v10426, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove69), (EN.Certificate.SharedKeys.v07732, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove79), (EN.Certificate.SharedKeys.v10440, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove71), (EN.Certificate.SharedKeys.v12850, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove77), (EN.Certificate.SharedKeys.v13636, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove73), (EN.Certificate.SharedKeys.v09895, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove52), (EN.Certificate.SharedKeys.v13043, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove53), (EN.Certificate.SharedKeys.v13474, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove56), (EN.Certificate.SharedKeys.v13848, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove57), (EN.Certificate.SharedKeys.v11139, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove60), (EN.Certificate.SharedKeys.v13855, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove61), (EN.Certificate.SharedKeys.v14761, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove64), (EN.Certificate.SharedKeys.v15051, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove65)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02566 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-229697) 67108864, #[(⟨5, 221, 0, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 0, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 762, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02569, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove49), (EN.Certificate.SharedKeys.v06231, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove80), (EN.Certificate.SharedKeys.v09620, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove70), (EN.Certificate.SharedKeys.v07732, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove79), (EN.Certificate.SharedKeys.v10440, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove71), (EN.Certificate.SharedKeys.v12522, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove76), (EN.Certificate.SharedKeys.v12837, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove72), (EN.Certificate.SharedKeys.v12850, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove77), (EN.Certificate.SharedKeys.v13636, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove73), (EN.Certificate.SharedKeys.v10297, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove58), (EN.Certificate.SharedKeys.v13481, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove59), (EN.Certificate.SharedKeys.v11139, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove60), (EN.Certificate.SharedKeys.v13855, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove61), (EN.Certificate.SharedKeys.v14661, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove62), (EN.Certificate.SharedKeys.v14736, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove63), (EN.Certificate.SharedKeys.v14761, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove64), (EN.Certificate.SharedKeys.v15051, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove65)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08301 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3251305) 67108864, #[(⟨6, 1749, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08307, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove81), (EN.Certificate.SharedKeys.v17692, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove82), (EN.Certificate.SharedKeys.v19084, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove83), (EN.Certificate.SharedKeys.v19141, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove2), (EN.Certificate.SharedKeys.v20846, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove4), (EN.Certificate.SharedKeys.v19086, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove84), (EN.Certificate.SharedKeys.v26049, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove85), (EN.Certificate.SharedKeys.v26212, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove6), (EN.Certificate.SharedKeys.v30350, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove8), (EN.Certificate.SharedKeys.v19131, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove86), (EN.Certificate.SharedKeys.v26198, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove87), (EN.Certificate.SharedKeys.v26311, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove88), (EN.Certificate.SharedKeys.v30565, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove12), (EN.Certificate.SharedKeys.v20847, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove89), (EN.Certificate.SharedKeys.v30351, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove90), (EN.Certificate.SharedKeys.v30573, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove14), (EN.Certificate.SharedKeys.v36857, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove16), (EN.Certificate.SharedKeys.v32066, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove34), (EN.Certificate.SharedKeys.v32230, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove36), (EN.Certificate.SharedKeys.v32622, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove18), (EN.Certificate.SharedKeys.v33183, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove20), (EN.Certificate.SharedKeys.v32231, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove38), (EN.Certificate.SharedKeys.v37031, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove40), (EN.Certificate.SharedKeys.v37086, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove22), (EN.Certificate.SharedKeys.v37196, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove24), (EN.Certificate.SharedKeys.v32600, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove42), (EN.Certificate.SharedKeys.v37087, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove91), (EN.Certificate.SharedKeys.v37246, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove26), (EN.Certificate.SharedKeys.v37385, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove28), (EN.Certificate.SharedKeys.v33185, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove46), (EN.Certificate.SharedKeys.v37197, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove48), (EN.Certificate.SharedKeys.v37386, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove30), (EN.Certificate.SharedKeys.v37489, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08301 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-148657) 4194304, #[(⟨6, 1749, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08306, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove81), (EN.Certificate.SharedKeys.v18092, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove92), (EN.Certificate.SharedKeys.v19084, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove83), (EN.Certificate.SharedKeys.v20041, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove3), (EN.Certificate.SharedKeys.v20846, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove4), (EN.Certificate.SharedKeys.v24650, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove93), (EN.Certificate.SharedKeys.v26049, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove85), (EN.Certificate.SharedKeys.v28147, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove7), (EN.Certificate.SharedKeys.v30350, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove8), (EN.Certificate.SharedKeys.v25765, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove94), (EN.Certificate.SharedKeys.v26198, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove87), (EN.Certificate.SharedKeys.v30440, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove11), (EN.Certificate.SharedKeys.v30565, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove12), (EN.Certificate.SharedKeys.v28148, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove95), (EN.Certificate.SharedKeys.v30351, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove90), (EN.Certificate.SharedKeys.v36811, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove15), (EN.Certificate.SharedKeys.v36857, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove16), (EN.Certificate.SharedKeys.v27612, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove35), (EN.Certificate.SharedKeys.v32230, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove36), (EN.Certificate.SharedKeys.v29719, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove19), (EN.Certificate.SharedKeys.v33183, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove20), (EN.Certificate.SharedKeys.v34906, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove39), (EN.Certificate.SharedKeys.v37031, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove40), (EN.Certificate.SharedKeys.v37108, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove23), (EN.Certificate.SharedKeys.v37196, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove24), (EN.Certificate.SharedKeys.v37045, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove96), (EN.Certificate.SharedKeys.v37087, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove91), (EN.Certificate.SharedKeys.v37307, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove27), (EN.Certificate.SharedKeys.v37385, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove28), (EN.Certificate.SharedKeys.v37109, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove47), (EN.Certificate.SharedKeys.v37197, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove48), (EN.Certificate.SharedKeys.v37434, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove31), (EN.Certificate.SharedKeys.v37489, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08301 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-327697) 67108864, #[(⟨6, 1749, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6892, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111988, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08305, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove81), (EN.Certificate.SharedKeys.v18465, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove1), (EN.Certificate.SharedKeys.v19141, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove2), (EN.Certificate.SharedKeys.v20041, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove3), (EN.Certificate.SharedKeys.v20846, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove4), (EN.Certificate.SharedKeys.v25779, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove5), (EN.Certificate.SharedKeys.v26212, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove6), (EN.Certificate.SharedKeys.v28147, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove7), (EN.Certificate.SharedKeys.v30350, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove8), (EN.Certificate.SharedKeys.v25860, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove97), (EN.Certificate.SharedKeys.v26311, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove88), (EN.Certificate.SharedKeys.v30440, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove11), (EN.Certificate.SharedKeys.v30565, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove12), (EN.Certificate.SharedKeys.v30447, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove13), (EN.Certificate.SharedKeys.v30573, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove14), (EN.Certificate.SharedKeys.v36811, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove15), (EN.Certificate.SharedKeys.v36857, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove16), (EN.Certificate.SharedKeys.v28464, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove17), (EN.Certificate.SharedKeys.v32622, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove18), (EN.Certificate.SharedKeys.v29719, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove19), (EN.Certificate.SharedKeys.v33183, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove20), (EN.Certificate.SharedKeys.v37044, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove21), (EN.Certificate.SharedKeys.v37086, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove22), (EN.Certificate.SharedKeys.v37108, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove23), (EN.Certificate.SharedKeys.v37196, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove24), (EN.Certificate.SharedKeys.v37221, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove25), (EN.Certificate.SharedKeys.v37246, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove26), (EN.Certificate.SharedKeys.v37307, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove27), (EN.Certificate.SharedKeys.v37385, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove28), (EN.Certificate.SharedKeys.v37308, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove29), (EN.Certificate.SharedKeys.v37386, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove30), (EN.Certificate.SharedKeys.v37434, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove31), (EN.Certificate.SharedKeys.v37489, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08301 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-329325) 67108864, #[(⟨6, 1749, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 6, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6829, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08304, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove81), (EN.Certificate.SharedKeys.v18096, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove98), (EN.Certificate.SharedKeys.v19086, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove84), (EN.Certificate.SharedKeys.v24650, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove93), (EN.Certificate.SharedKeys.v26049, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove85), (EN.Certificate.SharedKeys.v25779, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove5), (EN.Certificate.SharedKeys.v26212, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove6), (EN.Certificate.SharedKeys.v28147, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove7), (EN.Certificate.SharedKeys.v30350, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove8), (EN.Certificate.SharedKeys.v20042, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove99), (EN.Certificate.SharedKeys.v20847, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove89), (EN.Certificate.SharedKeys.v28148, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove95), (EN.Certificate.SharedKeys.v30351, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove90), (EN.Certificate.SharedKeys.v30447, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove13), (EN.Certificate.SharedKeys.v30573, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove14), (EN.Certificate.SharedKeys.v36811, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove15), (EN.Certificate.SharedKeys.v36857, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove16), (EN.Certificate.SharedKeys.v27616, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove37), (EN.Certificate.SharedKeys.v32231, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove38), (EN.Certificate.SharedKeys.v34906, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove39), (EN.Certificate.SharedKeys.v37031, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove40), (EN.Certificate.SharedKeys.v37044, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove21), (EN.Certificate.SharedKeys.v37086, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove22), (EN.Certificate.SharedKeys.v37108, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove23), (EN.Certificate.SharedKeys.v37196, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove24), (EN.Certificate.SharedKeys.v29721, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove45), (EN.Certificate.SharedKeys.v33185, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove46), (EN.Certificate.SharedKeys.v37109, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove47), (EN.Certificate.SharedKeys.v37197, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove48), (EN.Certificate.SharedKeys.v37308, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove29), (EN.Certificate.SharedKeys.v37386, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove30), (EN.Certificate.SharedKeys.v37434, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove31), (EN.Certificate.SharedKeys.v37489, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08301 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2421963) 33554432, #[(⟨6, 1749, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6892, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111988, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08303, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove81), (EN.Certificate.SharedKeys.v18437, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove100), (EN.Certificate.SharedKeys.v19131, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove86), (EN.Certificate.SharedKeys.v25765, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove94), (EN.Certificate.SharedKeys.v26198, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove87), (EN.Certificate.SharedKeys.v25860, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove97), (EN.Certificate.SharedKeys.v26311, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove88), (EN.Certificate.SharedKeys.v30440, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove11), (EN.Certificate.SharedKeys.v30565, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove12), (EN.Certificate.SharedKeys.v20042, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove99), (EN.Certificate.SharedKeys.v20847, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove89), (EN.Certificate.SharedKeys.v28148, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove95), (EN.Certificate.SharedKeys.v30351, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove90), (EN.Certificate.SharedKeys.v30447, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove13), (EN.Certificate.SharedKeys.v30573, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove14), (EN.Certificate.SharedKeys.v36811, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove15), (EN.Certificate.SharedKeys.v36857, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove16), (EN.Certificate.SharedKeys.v28437, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove41), (EN.Certificate.SharedKeys.v32600, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove42), (EN.Certificate.SharedKeys.v37045, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove96), (EN.Certificate.SharedKeys.v37087, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove91), (EN.Certificate.SharedKeys.v37221, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove25), (EN.Certificate.SharedKeys.v37246, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove26), (EN.Certificate.SharedKeys.v37307, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove27), (EN.Certificate.SharedKeys.v37385, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove28), (EN.Certificate.SharedKeys.v29721, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove45), (EN.Certificate.SharedKeys.v33185, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove46), (EN.Certificate.SharedKeys.v37109, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove47), (EN.Certificate.SharedKeys.v37197, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove48), (EN.Certificate.SharedKeys.v37308, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove29), (EN.Certificate.SharedKeys.v37386, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove30), (EN.Certificate.SharedKeys.v37434, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove31), (EN.Certificate.SharedKeys.v37489, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08301 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2704601) 67108864, #[(⟨6, 1749, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 43888, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111988, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08302, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove81), (EN.Certificate.SharedKeys.v25970, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove33), (EN.Certificate.SharedKeys.v32066, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove34), (EN.Certificate.SharedKeys.v27612, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove35), (EN.Certificate.SharedKeys.v32230, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove36), (EN.Certificate.SharedKeys.v28464, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove17), (EN.Certificate.SharedKeys.v32622, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove18), (EN.Certificate.SharedKeys.v29719, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove19), (EN.Certificate.SharedKeys.v33183, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove20), (EN.Certificate.SharedKeys.v27616, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove37), (EN.Certificate.SharedKeys.v32231, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove38), (EN.Certificate.SharedKeys.v34906, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove39), (EN.Certificate.SharedKeys.v37031, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove40), (EN.Certificate.SharedKeys.v37044, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove21), (EN.Certificate.SharedKeys.v37086, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove22), (EN.Certificate.SharedKeys.v37108, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove23), (EN.Certificate.SharedKeys.v37196, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove24), (EN.Certificate.SharedKeys.v28437, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove41), (EN.Certificate.SharedKeys.v32600, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove42), (EN.Certificate.SharedKeys.v37045, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove96), (EN.Certificate.SharedKeys.v37087, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove91), (EN.Certificate.SharedKeys.v37221, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove25), (EN.Certificate.SharedKeys.v37246, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove26), (EN.Certificate.SharedKeys.v37307, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove27), (EN.Certificate.SharedKeys.v37385, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove28), (EN.Certificate.SharedKeys.v29721, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove45), (EN.Certificate.SharedKeys.v33185, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove46), (EN.Certificate.SharedKeys.v37109, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove47), (EN.Certificate.SharedKeys.v37197, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove48), (EN.Certificate.SharedKeys.v37308, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove29), (EN.Certificate.SharedKeys.v37386, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove30), (EN.Certificate.SharedKeys.v37434, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove31), (EN.Certificate.SharedKeys.v37489, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02608 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1848035) 67108864, #[(⟨5, 221, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 0, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1749, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1916, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5950, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6014, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7100, 2, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7103, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02609, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove49), (EN.Certificate.SharedKeys.v08312, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove50), (EN.Certificate.SharedKeys.v09902, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove51), (EN.Certificate.SharedKeys.v09902, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove52), (EN.Certificate.SharedKeys.v13049, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove53), (EN.Certificate.SharedKeys.v10345, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove101), (EN.Certificate.SharedKeys.v11153, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove55), (EN.Certificate.SharedKeys.v13493, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove56), (EN.Certificate.SharedKeys.v13869, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove57), (EN.Certificate.SharedKeys.v10345, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove102), (EN.Certificate.SharedKeys.v13493, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove59), (EN.Certificate.SharedKeys.v11153, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove60), (EN.Certificate.SharedKeys.v13869, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove61), (EN.Certificate.SharedKeys.v14677, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove62), (EN.Certificate.SharedKeys.v14768, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove63), (EN.Certificate.SharedKeys.v14768, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove64), (EN.Certificate.SharedKeys.v15065, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove65)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02608 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1153909) 67108864, #[(⟨5, 221, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 0, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 701, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6014, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1883, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02615, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove103), (EN.Certificate.SharedKeys.v05534, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove66), (EN.Certificate.SharedKeys.v07645, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove67), (EN.Certificate.SharedKeys.v07739, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove68), (EN.Certificate.SharedKeys.v10468, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove69), (EN.Certificate.SharedKeys.v09653, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove70), (EN.Certificate.SharedKeys.v10468, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove71), (EN.Certificate.SharedKeys.v12862, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove72), (EN.Certificate.SharedKeys.v13657, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove73), (EN.Certificate.SharedKeys.v09902, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove51), (EN.Certificate.SharedKeys.v13049, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove53), (EN.Certificate.SharedKeys.v11153, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove55), (EN.Certificate.SharedKeys.v13869, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove57), (EN.Certificate.SharedKeys.v13493, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove59), (EN.Certificate.SharedKeys.v13869, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove61), (EN.Certificate.SharedKeys.v14768, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove63), (EN.Certificate.SharedKeys.v15065, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove65)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02608 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1069211) 33554432, #[(⟨5, 221, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 0, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 762, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7100, 2, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7101, 2, 11, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6011, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02611, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove103), (EN.Certificate.SharedKeys.v06273, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove74), (EN.Certificate.SharedKeys.v07739, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove68), (EN.Certificate.SharedKeys.v09653, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove75), (EN.Certificate.SharedKeys.v10468, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove69), (EN.Certificate.SharedKeys.v12536, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove76), (EN.Certificate.SharedKeys.v12862, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove72), (EN.Certificate.SharedKeys.v12862, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove77), (EN.Certificate.SharedKeys.v13657, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove73), (EN.Certificate.SharedKeys.v10345, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove101), (EN.Certificate.SharedKeys.v11153, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove55), (EN.Certificate.SharedKeys.v13493, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove56), (EN.Certificate.SharedKeys.v13869, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove57), (EN.Certificate.SharedKeys.v14677, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove62), (EN.Certificate.SharedKeys.v14768, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove63), (EN.Certificate.SharedKeys.v14768, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove64), (EN.Certificate.SharedKeys.v15065, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove65)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09792
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09808

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02608 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1153909) 67108864, #[(⟨5, 221, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 0, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 701, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6014, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 958, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02615, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove103), (EN.Certificate.SharedKeys.v05534, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove66), (EN.Certificate.SharedKeys.v07645, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove67), (EN.Certificate.SharedKeys.v07739, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove68), (EN.Certificate.SharedKeys.v10468, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove69), (EN.Certificate.SharedKeys.v09653, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove70), (EN.Certificate.SharedKeys.v10468, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove71), (EN.Certificate.SharedKeys.v12862, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove72), (EN.Certificate.SharedKeys.v13657, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove73), (EN.Certificate.SharedKeys.v09902, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove51), (EN.Certificate.SharedKeys.v13049, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove53), (EN.Certificate.SharedKeys.v11153, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove55), (EN.Certificate.SharedKeys.v13869, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove57), (EN.Certificate.SharedKeys.v13493, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove59), (EN.Certificate.SharedKeys.v13869, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove61), (EN.Certificate.SharedKeys.v14768, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove63), (EN.Certificate.SharedKeys.v15065, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove65)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02608 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1069211) 33554432, #[(⟨5, 221, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 0, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 762, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7100, 2, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7101, 2, 11, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 958, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02611, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove103), (EN.Certificate.SharedKeys.v06273, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove74), (EN.Certificate.SharedKeys.v07739, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove68), (EN.Certificate.SharedKeys.v09653, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove75), (EN.Certificate.SharedKeys.v10468, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove69), (EN.Certificate.SharedKeys.v12536, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove76), (EN.Certificate.SharedKeys.v12862, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove72), (EN.Certificate.SharedKeys.v12862, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove77), (EN.Certificate.SharedKeys.v13657, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove73), (EN.Certificate.SharedKeys.v10345, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove101), (EN.Certificate.SharedKeys.v11153, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove55), (EN.Certificate.SharedKeys.v13493, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove56), (EN.Certificate.SharedKeys.v13869, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove57), (EN.Certificate.SharedKeys.v14677, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove62), (EN.Certificate.SharedKeys.v14768, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove63), (EN.Certificate.SharedKeys.v14768, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove64), (EN.Certificate.SharedKeys.v15065, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove65)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08308 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (65261) 33554432, #[(⟨6, 1749, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43891, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43900, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111595, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48756, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111979, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111983, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111989, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08312, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove0), (EN.Certificate.SharedKeys.v17693, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove82), (EN.Certificate.SharedKeys.v19087, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove83), (EN.Certificate.SharedKeys.v19135, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove2), (EN.Certificate.SharedKeys.v20849, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove4), (EN.Certificate.SharedKeys.v19087, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove84), (EN.Certificate.SharedKeys.v26051, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove85), (EN.Certificate.SharedKeys.v26203, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove6), (EN.Certificate.SharedKeys.v30353, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove8), (EN.Certificate.SharedKeys.v19135, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove86), (EN.Certificate.SharedKeys.v26203, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove87), (EN.Certificate.SharedKeys.v26306, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove10), (EN.Certificate.SharedKeys.v30572, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove12), (EN.Certificate.SharedKeys.v20849, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove89), (EN.Certificate.SharedKeys.v30353, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove90), (EN.Certificate.SharedKeys.v30572, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove14), (EN.Certificate.SharedKeys.v36858, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove16), (EN.Certificate.SharedKeys.v32067, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove34), (EN.Certificate.SharedKeys.v32232, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove36), (EN.Certificate.SharedKeys.v32608, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove18), (EN.Certificate.SharedKeys.v33186, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove20), (EN.Certificate.SharedKeys.v32232, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove38), (EN.Certificate.SharedKeys.v37032, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove40), (EN.Certificate.SharedKeys.v37088, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove22), (EN.Certificate.SharedKeys.v37198, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove24), (EN.Certificate.SharedKeys.v32608, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove42), (EN.Certificate.SharedKeys.v37088, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove44), (EN.Certificate.SharedKeys.v37247, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove104), (EN.Certificate.SharedKeys.v37387, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove28), (EN.Certificate.SharedKeys.v33186, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove46), (EN.Certificate.SharedKeys.v37198, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove48), (EN.Certificate.SharedKeys.v37387, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove30), (EN.Certificate.SharedKeys.v37490, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08308 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-719645) 33554432, #[(⟨6, 1749, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6829, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43878, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111983, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111980, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08311, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove0), (EN.Certificate.SharedKeys.v18097, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove92), (EN.Certificate.SharedKeys.v19087, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove83), (EN.Certificate.SharedKeys.v20043, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove3), (EN.Certificate.SharedKeys.v20849, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove4), (EN.Certificate.SharedKeys.v24653, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove93), (EN.Certificate.SharedKeys.v26051, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove85), (EN.Certificate.SharedKeys.v28150, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove7), (EN.Certificate.SharedKeys.v30353, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove8), (EN.Certificate.SharedKeys.v25770, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove94), (EN.Certificate.SharedKeys.v26203, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove87), (EN.Certificate.SharedKeys.v30446, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove11), (EN.Certificate.SharedKeys.v30572, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove12), (EN.Certificate.SharedKeys.v28150, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove95), (EN.Certificate.SharedKeys.v30353, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove90), (EN.Certificate.SharedKeys.v36812, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove15), (EN.Certificate.SharedKeys.v36858, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove16), (EN.Certificate.SharedKeys.v27617, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove35), (EN.Certificate.SharedKeys.v32232, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove36), (EN.Certificate.SharedKeys.v29722, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove19), (EN.Certificate.SharedKeys.v33186, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove20), (EN.Certificate.SharedKeys.v34909, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove39), (EN.Certificate.SharedKeys.v37032, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove40), (EN.Certificate.SharedKeys.v37110, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove23), (EN.Certificate.SharedKeys.v37198, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove24), (EN.Certificate.SharedKeys.v37046, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove43), (EN.Certificate.SharedKeys.v37088, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove44), (EN.Certificate.SharedKeys.v37309, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove27), (EN.Certificate.SharedKeys.v37387, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove28), (EN.Certificate.SharedKeys.v37110, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove47), (EN.Certificate.SharedKeys.v37198, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove48), (EN.Certificate.SharedKeys.v37435, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove31), (EN.Certificate.SharedKeys.v37490, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08308 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-173279) 8388608, #[(⟨6, 1749, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6892, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48053, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111594, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111988, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111991, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111998, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08310, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove0), (EN.Certificate.SharedKeys.v18444, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove1), (EN.Certificate.SharedKeys.v19135, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove2), (EN.Certificate.SharedKeys.v20043, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove3), (EN.Certificate.SharedKeys.v20849, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove4), (EN.Certificate.SharedKeys.v25770, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove5), (EN.Certificate.SharedKeys.v26203, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove6), (EN.Certificate.SharedKeys.v28150, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove7), (EN.Certificate.SharedKeys.v30353, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove8), (EN.Certificate.SharedKeys.v25855, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove9), (EN.Certificate.SharedKeys.v26306, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove10), (EN.Certificate.SharedKeys.v30446, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove11), (EN.Certificate.SharedKeys.v30572, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove12), (EN.Certificate.SharedKeys.v30446, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove13), (EN.Certificate.SharedKeys.v30572, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove14), (EN.Certificate.SharedKeys.v36812, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove15), (EN.Certificate.SharedKeys.v36858, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove16), (EN.Certificate.SharedKeys.v28452, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove17), (EN.Certificate.SharedKeys.v32608, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove18), (EN.Certificate.SharedKeys.v29722, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove19), (EN.Certificate.SharedKeys.v33186, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove20), (EN.Certificate.SharedKeys.v37046, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove21), (EN.Certificate.SharedKeys.v37088, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove22), (EN.Certificate.SharedKeys.v37110, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove23), (EN.Certificate.SharedKeys.v37198, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove24), (EN.Certificate.SharedKeys.v37222, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove105), (EN.Certificate.SharedKeys.v37247, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove104), (EN.Certificate.SharedKeys.v37309, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove27), (EN.Certificate.SharedKeys.v37387, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove28), (EN.Certificate.SharedKeys.v37309, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove29), (EN.Certificate.SharedKeys.v37387, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove30), (EN.Certificate.SharedKeys.v37435, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove31), (EN.Certificate.SharedKeys.v37490, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08308 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-719645) 33554432, #[(⟨6, 1749, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6829, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7862, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111983, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08311, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove0), (EN.Certificate.SharedKeys.v18097, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove92), (EN.Certificate.SharedKeys.v19087, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove83), (EN.Certificate.SharedKeys.v20043, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove3), (EN.Certificate.SharedKeys.v20849, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove4), (EN.Certificate.SharedKeys.v24653, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove93), (EN.Certificate.SharedKeys.v26051, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove85), (EN.Certificate.SharedKeys.v28150, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove7), (EN.Certificate.SharedKeys.v30353, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove8), (EN.Certificate.SharedKeys.v25770, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove94), (EN.Certificate.SharedKeys.v26203, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove87), (EN.Certificate.SharedKeys.v30446, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove11), (EN.Certificate.SharedKeys.v30572, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove12), (EN.Certificate.SharedKeys.v28150, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove95), (EN.Certificate.SharedKeys.v30353, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove90), (EN.Certificate.SharedKeys.v36812, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove15), (EN.Certificate.SharedKeys.v36858, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove16), (EN.Certificate.SharedKeys.v27617, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove35), (EN.Certificate.SharedKeys.v32232, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove36), (EN.Certificate.SharedKeys.v29722, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove19), (EN.Certificate.SharedKeys.v33186, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove20), (EN.Certificate.SharedKeys.v34909, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove39), (EN.Certificate.SharedKeys.v37032, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove40), (EN.Certificate.SharedKeys.v37110, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove23), (EN.Certificate.SharedKeys.v37198, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove24), (EN.Certificate.SharedKeys.v37046, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove43), (EN.Certificate.SharedKeys.v37088, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove44), (EN.Certificate.SharedKeys.v37309, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove27), (EN.Certificate.SharedKeys.v37387, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove28), (EN.Certificate.SharedKeys.v37110, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove47), (EN.Certificate.SharedKeys.v37198, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove48), (EN.Certificate.SharedKeys.v37435, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove31), (EN.Certificate.SharedKeys.v37490, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08308 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-173279) 8388608, #[(⟨6, 1749, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6892, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48053, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7862, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111988, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111991, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08310, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove0), (EN.Certificate.SharedKeys.v18444, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove1), (EN.Certificate.SharedKeys.v19135, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove2), (EN.Certificate.SharedKeys.v20043, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove3), (EN.Certificate.SharedKeys.v20849, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove4), (EN.Certificate.SharedKeys.v25770, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove5), (EN.Certificate.SharedKeys.v26203, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove6), (EN.Certificate.SharedKeys.v28150, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove7), (EN.Certificate.SharedKeys.v30353, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove8), (EN.Certificate.SharedKeys.v25855, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove9), (EN.Certificate.SharedKeys.v26306, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove10), (EN.Certificate.SharedKeys.v30446, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove11), (EN.Certificate.SharedKeys.v30572, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove12), (EN.Certificate.SharedKeys.v30446, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove13), (EN.Certificate.SharedKeys.v30572, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove14), (EN.Certificate.SharedKeys.v36812, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove15), (EN.Certificate.SharedKeys.v36858, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove16), (EN.Certificate.SharedKeys.v28452, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove17), (EN.Certificate.SharedKeys.v32608, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove18), (EN.Certificate.SharedKeys.v29722, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove19), (EN.Certificate.SharedKeys.v33186, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove20), (EN.Certificate.SharedKeys.v37046, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove21), (EN.Certificate.SharedKeys.v37088, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove22), (EN.Certificate.SharedKeys.v37110, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove23), (EN.Certificate.SharedKeys.v37198, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove24), (EN.Certificate.SharedKeys.v37222, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove105), (EN.Certificate.SharedKeys.v37247, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove104), (EN.Certificate.SharedKeys.v37309, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove27), (EN.Certificate.SharedKeys.v37387, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove28), (EN.Certificate.SharedKeys.v37309, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove29), (EN.Certificate.SharedKeys.v37387, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove30), (EN.Certificate.SharedKeys.v37435, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove31), (EN.Certificate.SharedKeys.v37490, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08308 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-6913783) 67108864, #[(⟨6, 1749, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 43888, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48756, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59065, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111981, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111982, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111983, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111988, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111991, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111998, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08309, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove0), (EN.Certificate.SharedKeys.v25972, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove33), (EN.Certificate.SharedKeys.v32067, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove34), (EN.Certificate.SharedKeys.v27617, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove35), (EN.Certificate.SharedKeys.v32232, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove36), (EN.Certificate.SharedKeys.v28452, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove17), (EN.Certificate.SharedKeys.v32608, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove18), (EN.Certificate.SharedKeys.v29722, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove19), (EN.Certificate.SharedKeys.v33186, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove20), (EN.Certificate.SharedKeys.v27617, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove37), (EN.Certificate.SharedKeys.v32232, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove38), (EN.Certificate.SharedKeys.v34909, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove39), (EN.Certificate.SharedKeys.v37032, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove40), (EN.Certificate.SharedKeys.v37046, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove21), (EN.Certificate.SharedKeys.v37088, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove22), (EN.Certificate.SharedKeys.v37110, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove23), (EN.Certificate.SharedKeys.v37198, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove24), (EN.Certificate.SharedKeys.v28452, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove41), (EN.Certificate.SharedKeys.v32608, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove42), (EN.Certificate.SharedKeys.v37046, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove43), (EN.Certificate.SharedKeys.v37088, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove44), (EN.Certificate.SharedKeys.v37222, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove105), (EN.Certificate.SharedKeys.v37247, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove104), (EN.Certificate.SharedKeys.v37309, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove27), (EN.Certificate.SharedKeys.v37387, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove28), (EN.Certificate.SharedKeys.v29722, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove45), (EN.Certificate.SharedKeys.v33186, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove46), (EN.Certificate.SharedKeys.v37110, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove47), (EN.Certificate.SharedKeys.v37198, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove48), (EN.Certificate.SharedKeys.v37309, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove29), (EN.Certificate.SharedKeys.v37387, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove30), (EN.Certificate.SharedKeys.v37435, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove31), (EN.Certificate.SharedKeys.v37490, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02621 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-223345) 67108864, #[(⟨5, 221, 2, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1749, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7100, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02622, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove49), (EN.Certificate.SharedKeys.v08319, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove50), (EN.Certificate.SharedKeys.v09909, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove51), (EN.Certificate.SharedKeys.v10035, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove52), (EN.Certificate.SharedKeys.v13107, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove53), (EN.Certificate.SharedKeys.v10403, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove54), (EN.Certificate.SharedKeys.v11173, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove55), (EN.Certificate.SharedKeys.v13568, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove56), (EN.Certificate.SharedKeys.v13935, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove57), (EN.Certificate.SharedKeys.v10279, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove58), (EN.Certificate.SharedKeys.v13461, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove106), (EN.Certificate.SharedKeys.v11200, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove60), (EN.Certificate.SharedKeys.v13967, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove61), (EN.Certificate.SharedKeys.v14680, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove62), (EN.Certificate.SharedKeys.v14828, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove63), (EN.Certificate.SharedKeys.v14859, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove107), (EN.Certificate.SharedKeys.v15070, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove65)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02621 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (60955) 4194304, #[(⟨5, 221, 2, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 2, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02636, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove49), (EN.Certificate.SharedKeys.v05541, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove66), (EN.Certificate.SharedKeys.v07649, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove67), (EN.Certificate.SharedKeys.v07784, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove68), (EN.Certificate.SharedKeys.v10531, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove69), (EN.Certificate.SharedKeys.v09614, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove108), (EN.Certificate.SharedKeys.v10622, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove71), (EN.Certificate.SharedKeys.v12875, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove72), (EN.Certificate.SharedKeys.v13723, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove73), (EN.Certificate.SharedKeys.v09909, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove51), (EN.Certificate.SharedKeys.v13107, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove53), (EN.Certificate.SharedKeys.v11173, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove55), (EN.Certificate.SharedKeys.v13935, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove57), (EN.Certificate.SharedKeys.v13461, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove106), (EN.Certificate.SharedKeys.v13967, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove61), (EN.Certificate.SharedKeys.v14828, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove63), (EN.Certificate.SharedKeys.v15070, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove65)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02621 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-754381) 33554432, #[(⟨5, 221, 2, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 2, 2, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 762, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7100, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02627, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove49), (EN.Certificate.SharedKeys.v06385, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove74), (EN.Certificate.SharedKeys.v07784, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove68), (EN.Certificate.SharedKeys.v09707, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove75), (EN.Certificate.SharedKeys.v10531, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove69), (EN.Certificate.SharedKeys.v12546, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove76), (EN.Certificate.SharedKeys.v12875, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove72), (EN.Certificate.SharedKeys.v12961, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove77), (EN.Certificate.SharedKeys.v13723, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove73), (EN.Certificate.SharedKeys.v10403, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove54), (EN.Certificate.SharedKeys.v11173, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove55), (EN.Certificate.SharedKeys.v13568, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove56), (EN.Certificate.SharedKeys.v13935, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove57), (EN.Certificate.SharedKeys.v14680, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove62), (EN.Certificate.SharedKeys.v14828, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove63), (EN.Certificate.SharedKeys.v14859, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove107), (EN.Certificate.SharedKeys.v15070, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove65)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02621 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-118177) 67108864, #[(⟨5, 221, 2, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 2, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 701, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02631, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove49), (EN.Certificate.SharedKeys.v05646, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove78), (EN.Certificate.SharedKeys.v07649, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove67), (EN.Certificate.SharedKeys.v09707, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove75), (EN.Certificate.SharedKeys.v10531, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove69), (EN.Certificate.SharedKeys.v07824, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove79), (EN.Certificate.SharedKeys.v10622, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove71), (EN.Certificate.SharedKeys.v12961, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove77), (EN.Certificate.SharedKeys.v13723, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove73), (EN.Certificate.SharedKeys.v10035, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove52), (EN.Certificate.SharedKeys.v13107, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove53), (EN.Certificate.SharedKeys.v13568, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove56), (EN.Certificate.SharedKeys.v13935, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove57), (EN.Certificate.SharedKeys.v11200, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove60), (EN.Certificate.SharedKeys.v13967, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove61), (EN.Certificate.SharedKeys.v14859, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove107), (EN.Certificate.SharedKeys.v15070, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove65)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02621 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-434513) 67108864, #[(⟨5, 221, 2, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 2, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7100, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02624, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove49), (EN.Certificate.SharedKeys.v06210, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove80), (EN.Certificate.SharedKeys.v09614, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove108), (EN.Certificate.SharedKeys.v07824, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove79), (EN.Certificate.SharedKeys.v10622, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove71), (EN.Certificate.SharedKeys.v12546, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove76), (EN.Certificate.SharedKeys.v12875, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove72), (EN.Certificate.SharedKeys.v12961, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove77), (EN.Certificate.SharedKeys.v13723, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove73), (EN.Certificate.SharedKeys.v10279, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove58), (EN.Certificate.SharedKeys.v13461, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove106), (EN.Certificate.SharedKeys.v11200, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove60), (EN.Certificate.SharedKeys.v13967, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove61), (EN.Certificate.SharedKeys.v14680, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove62), (EN.Certificate.SharedKeys.v14828, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove63), (EN.Certificate.SharedKeys.v14859, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove107), (EN.Certificate.SharedKeys.v15070, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove65)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08313 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1537597) 67108864, #[(⟨6, 1749, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08319, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove81), (EN.Certificate.SharedKeys.v17694, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove82), (EN.Certificate.SharedKeys.v19088, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove83), (EN.Certificate.SharedKeys.v19142, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove2), (EN.Certificate.SharedKeys.v20850, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove4), (EN.Certificate.SharedKeys.v19095, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove84), (EN.Certificate.SharedKeys.v26052, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove85), (EN.Certificate.SharedKeys.v26215, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove6), (EN.Certificate.SharedKeys.v30355, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove8), (EN.Certificate.SharedKeys.v19128, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove86), (EN.Certificate.SharedKeys.v26195, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove87), (EN.Certificate.SharedKeys.v26307, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove88), (EN.Certificate.SharedKeys.v30564, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove12), (EN.Certificate.SharedKeys.v20853, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove89), (EN.Certificate.SharedKeys.v30359, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove90), (EN.Certificate.SharedKeys.v30582, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove14), (EN.Certificate.SharedKeys.v36859, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove16), (EN.Certificate.SharedKeys.v32070, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove34), (EN.Certificate.SharedKeys.v32237, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove36), (EN.Certificate.SharedKeys.v32627, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove18), (EN.Certificate.SharedKeys.v33191, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove20), (EN.Certificate.SharedKeys.v32244, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove38), (EN.Certificate.SharedKeys.v37033, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove40), (EN.Certificate.SharedKeys.v37089, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove22), (EN.Certificate.SharedKeys.v37199, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove24), (EN.Certificate.SharedKeys.v32597, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove42), (EN.Certificate.SharedKeys.v37085, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove91), (EN.Certificate.SharedKeys.v37248, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove109), (EN.Certificate.SharedKeys.v37388, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove28), (EN.Certificate.SharedKeys.v33206, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove46), (EN.Certificate.SharedKeys.v37202, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove48), (EN.Certificate.SharedKeys.v37391, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove30), (EN.Certificate.SharedKeys.v37491, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08313 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-354177) 16777216, #[(⟨6, 1749, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08318, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove81), (EN.Certificate.SharedKeys.v18098, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove92), (EN.Certificate.SharedKeys.v19088, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove83), (EN.Certificate.SharedKeys.v20046, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove3), (EN.Certificate.SharedKeys.v20850, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove4), (EN.Certificate.SharedKeys.v24662, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove93), (EN.Certificate.SharedKeys.v26052, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove85), (EN.Certificate.SharedKeys.v28162, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove7), (EN.Certificate.SharedKeys.v30355, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove8), (EN.Certificate.SharedKeys.v25762, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove94), (EN.Certificate.SharedKeys.v26195, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove87), (EN.Certificate.SharedKeys.v30438, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove11), (EN.Certificate.SharedKeys.v30564, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove12), (EN.Certificate.SharedKeys.v28169, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove95), (EN.Certificate.SharedKeys.v30359, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove90), (EN.Certificate.SharedKeys.v36813, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove15), (EN.Certificate.SharedKeys.v36859, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove16), (EN.Certificate.SharedKeys.v27619, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove35), (EN.Certificate.SharedKeys.v32237, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove36), (EN.Certificate.SharedKeys.v29726, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove19), (EN.Certificate.SharedKeys.v33191, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove20), (EN.Certificate.SharedKeys.v34910, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove39), (EN.Certificate.SharedKeys.v37033, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove40), (EN.Certificate.SharedKeys.v37115, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove23), (EN.Certificate.SharedKeys.v37199, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove24), (EN.Certificate.SharedKeys.v37043, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove96), (EN.Certificate.SharedKeys.v37085, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove91), (EN.Certificate.SharedKeys.v37310, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove27), (EN.Certificate.SharedKeys.v37388, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove28), (EN.Certificate.SharedKeys.v37121, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove47), (EN.Certificate.SharedKeys.v37202, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove48), (EN.Certificate.SharedKeys.v37436, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove31), (EN.Certificate.SharedKeys.v37491, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08313 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3034691) 67108864, #[(⟨6, 1749, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6892, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111988, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08317, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove81), (EN.Certificate.SharedKeys.v18466, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove1), (EN.Certificate.SharedKeys.v19142, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove2), (EN.Certificate.SharedKeys.v20046, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove3), (EN.Certificate.SharedKeys.v20850, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove4), (EN.Certificate.SharedKeys.v25782, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove5), (EN.Certificate.SharedKeys.v26215, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove6), (EN.Certificate.SharedKeys.v28162, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove7), (EN.Certificate.SharedKeys.v30355, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove8), (EN.Certificate.SharedKeys.v25856, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove97), (EN.Certificate.SharedKeys.v26307, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove88), (EN.Certificate.SharedKeys.v30438, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove11), (EN.Certificate.SharedKeys.v30564, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove12), (EN.Certificate.SharedKeys.v30453, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove13), (EN.Certificate.SharedKeys.v30582, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove14), (EN.Certificate.SharedKeys.v36813, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove15), (EN.Certificate.SharedKeys.v36859, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove16), (EN.Certificate.SharedKeys.v28468, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove17), (EN.Certificate.SharedKeys.v32627, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove18), (EN.Certificate.SharedKeys.v29726, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove19), (EN.Certificate.SharedKeys.v33191, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove20), (EN.Certificate.SharedKeys.v37051, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove21), (EN.Certificate.SharedKeys.v37089, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove22), (EN.Certificate.SharedKeys.v37115, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove23), (EN.Certificate.SharedKeys.v37199, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove24), (EN.Certificate.SharedKeys.v37223, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove110), (EN.Certificate.SharedKeys.v37248, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove109), (EN.Certificate.SharedKeys.v37310, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove27), (EN.Certificate.SharedKeys.v37388, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove28), (EN.Certificate.SharedKeys.v37313, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove29), (EN.Certificate.SharedKeys.v37391, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove30), (EN.Certificate.SharedKeys.v37436, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove31), (EN.Certificate.SharedKeys.v37491, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09808
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09824

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08313 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-854765) 67108864, #[(⟨6, 1749, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6829, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08316, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove81), (EN.Certificate.SharedKeys.v18116, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove98), (EN.Certificate.SharedKeys.v19095, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove84), (EN.Certificate.SharedKeys.v24662, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove93), (EN.Certificate.SharedKeys.v26052, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove85), (EN.Certificate.SharedKeys.v25782, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove5), (EN.Certificate.SharedKeys.v26215, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove6), (EN.Certificate.SharedKeys.v28162, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove7), (EN.Certificate.SharedKeys.v30355, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove8), (EN.Certificate.SharedKeys.v20053, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove99), (EN.Certificate.SharedKeys.v20853, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove89), (EN.Certificate.SharedKeys.v28169, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove95), (EN.Certificate.SharedKeys.v30359, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove90), (EN.Certificate.SharedKeys.v30453, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove13), (EN.Certificate.SharedKeys.v30582, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove14), (EN.Certificate.SharedKeys.v36813, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove15), (EN.Certificate.SharedKeys.v36859, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove16), (EN.Certificate.SharedKeys.v27626, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove111), (EN.Certificate.SharedKeys.v32244, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove38), (EN.Certificate.SharedKeys.v34910, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove39), (EN.Certificate.SharedKeys.v37033, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove40), (EN.Certificate.SharedKeys.v37051, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove21), (EN.Certificate.SharedKeys.v37089, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove22), (EN.Certificate.SharedKeys.v37115, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove23), (EN.Certificate.SharedKeys.v37199, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove24), (EN.Certificate.SharedKeys.v29739, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove45), (EN.Certificate.SharedKeys.v33206, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove46), (EN.Certificate.SharedKeys.v37121, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove47), (EN.Certificate.SharedKeys.v37202, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove48), (EN.Certificate.SharedKeys.v37313, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove29), (EN.Certificate.SharedKeys.v37391, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove30), (EN.Certificate.SharedKeys.v37436, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove31), (EN.Certificate.SharedKeys.v37491, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08313 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (408891) 67108864, #[(⟨6, 1749, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111988, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08315, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove81), (EN.Certificate.SharedKeys.v18431, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove100), (EN.Certificate.SharedKeys.v19128, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove86), (EN.Certificate.SharedKeys.v25762, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove94), (EN.Certificate.SharedKeys.v26195, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove87), (EN.Certificate.SharedKeys.v25856, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove97), (EN.Certificate.SharedKeys.v26307, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove88), (EN.Certificate.SharedKeys.v30438, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove11), (EN.Certificate.SharedKeys.v30564, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove12), (EN.Certificate.SharedKeys.v20053, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove99), (EN.Certificate.SharedKeys.v20853, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove89), (EN.Certificate.SharedKeys.v28169, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove95), (EN.Certificate.SharedKeys.v30359, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove90), (EN.Certificate.SharedKeys.v30453, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove13), (EN.Certificate.SharedKeys.v30582, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove14), (EN.Certificate.SharedKeys.v36813, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove15), (EN.Certificate.SharedKeys.v36859, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove16), (EN.Certificate.SharedKeys.v28433, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove41), (EN.Certificate.SharedKeys.v32597, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove42), (EN.Certificate.SharedKeys.v37043, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove96), (EN.Certificate.SharedKeys.v37085, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove91), (EN.Certificate.SharedKeys.v37223, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove110), (EN.Certificate.SharedKeys.v37248, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove109), (EN.Certificate.SharedKeys.v37310, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove27), (EN.Certificate.SharedKeys.v37388, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove28), (EN.Certificate.SharedKeys.v29739, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove45), (EN.Certificate.SharedKeys.v33206, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove46), (EN.Certificate.SharedKeys.v37121, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove47), (EN.Certificate.SharedKeys.v37202, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove48), (EN.Certificate.SharedKeys.v37313, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove29), (EN.Certificate.SharedKeys.v37391, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove30), (EN.Certificate.SharedKeys.v37436, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove31), (EN.Certificate.SharedKeys.v37491, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08313 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-794101) 8388608, #[(⟨6, 1749, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 43888, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111988, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08314, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove81), (EN.Certificate.SharedKeys.v25973, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove33), (EN.Certificate.SharedKeys.v32070, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove34), (EN.Certificate.SharedKeys.v27619, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove35), (EN.Certificate.SharedKeys.v32237, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove36), (EN.Certificate.SharedKeys.v28468, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove17), (EN.Certificate.SharedKeys.v32627, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove18), (EN.Certificate.SharedKeys.v29726, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove19), (EN.Certificate.SharedKeys.v33191, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove20), (EN.Certificate.SharedKeys.v27626, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove111), (EN.Certificate.SharedKeys.v32244, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove38), (EN.Certificate.SharedKeys.v34910, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove39), (EN.Certificate.SharedKeys.v37033, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove40), (EN.Certificate.SharedKeys.v37051, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove21), (EN.Certificate.SharedKeys.v37089, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove22), (EN.Certificate.SharedKeys.v37115, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove23), (EN.Certificate.SharedKeys.v37199, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove24), (EN.Certificate.SharedKeys.v28433, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove41), (EN.Certificate.SharedKeys.v32597, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove42), (EN.Certificate.SharedKeys.v37043, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove96), (EN.Certificate.SharedKeys.v37085, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove91), (EN.Certificate.SharedKeys.v37223, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove110), (EN.Certificate.SharedKeys.v37248, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove109), (EN.Certificate.SharedKeys.v37310, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove27), (EN.Certificate.SharedKeys.v37388, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove28), (EN.Certificate.SharedKeys.v29739, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove45), (EN.Certificate.SharedKeys.v33206, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove46), (EN.Certificate.SharedKeys.v37121, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove47), (EN.Certificate.SharedKeys.v37202, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove48), (EN.Certificate.SharedKeys.v37313, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove29), (EN.Certificate.SharedKeys.v37391, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove30), (EN.Certificate.SharedKeys.v37436, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove31), (EN.Certificate.SharedKeys.v37491, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02663 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2990835) 33554432, #[(⟨5, 221, 2, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 2, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1749, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1916, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2014, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5950, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 8, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6014, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7100, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7103, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02664, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove49), (EN.Certificate.SharedKeys.v08324, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove50), (EN.Certificate.SharedKeys.v09937, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove51), (EN.Certificate.SharedKeys.v09937, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove52), (EN.Certificate.SharedKeys.v13113, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove53), (EN.Certificate.SharedKeys.v10304, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove54), (EN.Certificate.SharedKeys.v11180, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove55), (EN.Certificate.SharedKeys.v13494, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove112), (EN.Certificate.SharedKeys.v13941, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove57), (EN.Certificate.SharedKeys.v10304, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove58), (EN.Certificate.SharedKeys.v13494, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove106), (EN.Certificate.SharedKeys.v11180, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove60), (EN.Certificate.SharedKeys.v13941, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove61), (EN.Certificate.SharedKeys.v14683, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove113), (EN.Certificate.SharedKeys.v14839, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove63), (EN.Certificate.SharedKeys.v14839, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove64), (EN.Certificate.SharedKeys.v15084, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove65)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02663 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-69545) 4194304, #[(⟨5, 221, 2, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 2, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 701, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6014, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1883, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02670, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove103), (EN.Certificate.SharedKeys.v05562, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove66), (EN.Certificate.SharedKeys.v07662, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove67), (EN.Certificate.SharedKeys.v07797, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove68), (EN.Certificate.SharedKeys.v10545, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove69), (EN.Certificate.SharedKeys.v09654, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove108), (EN.Certificate.SharedKeys.v10545, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove71), (EN.Certificate.SharedKeys.v12895, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove72), (EN.Certificate.SharedKeys.v13737, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove73), (EN.Certificate.SharedKeys.v09937, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove51), (EN.Certificate.SharedKeys.v13113, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove53), (EN.Certificate.SharedKeys.v11180, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove55), (EN.Certificate.SharedKeys.v13941, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove57), (EN.Certificate.SharedKeys.v13494, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove106), (EN.Certificate.SharedKeys.v13941, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove61), (EN.Certificate.SharedKeys.v14839, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove63), (EN.Certificate.SharedKeys.v15084, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove65)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02663 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-342467) 67108864, #[(⟨5, 221, 2, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 2, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 762, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7100, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7101, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6011, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02666, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove103), (EN.Certificate.SharedKeys.v06245, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove74), (EN.Certificate.SharedKeys.v07797, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove68), (EN.Certificate.SharedKeys.v09654, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove114), (EN.Certificate.SharedKeys.v10545, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove69), (EN.Certificate.SharedKeys.v12557, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove76), (EN.Certificate.SharedKeys.v12895, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove72), (EN.Certificate.SharedKeys.v12895, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove77), (EN.Certificate.SharedKeys.v13737, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove73), (EN.Certificate.SharedKeys.v10304, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove54), (EN.Certificate.SharedKeys.v11180, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove55), (EN.Certificate.SharedKeys.v13494, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove112), (EN.Certificate.SharedKeys.v13941, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove57), (EN.Certificate.SharedKeys.v14683, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove113), (EN.Certificate.SharedKeys.v14839, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove63), (EN.Certificate.SharedKeys.v14839, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove64), (EN.Certificate.SharedKeys.v15084, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove65)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02663 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-69545) 4194304, #[(⟨5, 221, 2, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 2, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 701, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6014, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 958, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02670, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove103), (EN.Certificate.SharedKeys.v05562, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove66), (EN.Certificate.SharedKeys.v07662, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove67), (EN.Certificate.SharedKeys.v07797, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove68), (EN.Certificate.SharedKeys.v10545, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove69), (EN.Certificate.SharedKeys.v09654, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove108), (EN.Certificate.SharedKeys.v10545, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove71), (EN.Certificate.SharedKeys.v12895, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove72), (EN.Certificate.SharedKeys.v13737, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove73), (EN.Certificate.SharedKeys.v09937, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove51), (EN.Certificate.SharedKeys.v13113, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove53), (EN.Certificate.SharedKeys.v11180, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove55), (EN.Certificate.SharedKeys.v13941, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove57), (EN.Certificate.SharedKeys.v13494, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove106), (EN.Certificate.SharedKeys.v13941, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove61), (EN.Certificate.SharedKeys.v14839, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove63), (EN.Certificate.SharedKeys.v15084, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove65)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02663 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-342467) 67108864, #[(⟨5, 221, 2, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 2, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 762, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7100, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7101, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 958, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02666, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove103), (EN.Certificate.SharedKeys.v06245, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove74), (EN.Certificate.SharedKeys.v07797, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove68), (EN.Certificate.SharedKeys.v09654, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove114), (EN.Certificate.SharedKeys.v10545, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove69), (EN.Certificate.SharedKeys.v12557, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove76), (EN.Certificate.SharedKeys.v12895, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove72), (EN.Certificate.SharedKeys.v12895, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove77), (EN.Certificate.SharedKeys.v13737, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove73), (EN.Certificate.SharedKeys.v10304, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove54), (EN.Certificate.SharedKeys.v11180, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove55), (EN.Certificate.SharedKeys.v13494, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove112), (EN.Certificate.SharedKeys.v13941, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove57), (EN.Certificate.SharedKeys.v14683, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove113), (EN.Certificate.SharedKeys.v14839, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove63), (EN.Certificate.SharedKeys.v14839, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove64), (EN.Certificate.SharedKeys.v15084, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove65)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08320 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-725607) 67108864, #[(⟨6, 1749, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43891, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43900, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111595, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48756, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111979, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111983, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111989, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08324, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove0), (EN.Certificate.SharedKeys.v17695, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove82), (EN.Certificate.SharedKeys.v19090, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove83), (EN.Certificate.SharedKeys.v19132, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove2), (EN.Certificate.SharedKeys.v20851, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove4), (EN.Certificate.SharedKeys.v19090, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove84), (EN.Certificate.SharedKeys.v26054, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove85), (EN.Certificate.SharedKeys.v26200, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove6), (EN.Certificate.SharedKeys.v30356, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove8), (EN.Certificate.SharedKeys.v19132, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove86), (EN.Certificate.SharedKeys.v26200, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove87), (EN.Certificate.SharedKeys.v26309, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove10), (EN.Certificate.SharedKeys.v30568, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove12), (EN.Certificate.SharedKeys.v20851, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove89), (EN.Certificate.SharedKeys.v30356, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove90), (EN.Certificate.SharedKeys.v30568, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove14), (EN.Certificate.SharedKeys.v36860, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove16), (EN.Certificate.SharedKeys.v32071, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove34), (EN.Certificate.SharedKeys.v32238, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove36), (EN.Certificate.SharedKeys.v32601, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove18), (EN.Certificate.SharedKeys.v33193, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove20), (EN.Certificate.SharedKeys.v32238, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove38), (EN.Certificate.SharedKeys.v37034, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove40), (EN.Certificate.SharedKeys.v37088, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove115), (EN.Certificate.SharedKeys.v37200, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove24), (EN.Certificate.SharedKeys.v32601, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove42), (EN.Certificate.SharedKeys.v37088, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove91), (EN.Certificate.SharedKeys.v37249, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove104), (EN.Certificate.SharedKeys.v37389, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove28), (EN.Certificate.SharedKeys.v33193, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove46), (EN.Certificate.SharedKeys.v37200, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove48), (EN.Certificate.SharedKeys.v37389, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove30), (EN.Certificate.SharedKeys.v37492, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08320 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1240493) 16777216, #[(⟨6, 1749, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6829, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43878, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111983, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111980, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08323, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove0), (EN.Certificate.SharedKeys.v18102, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove92), (EN.Certificate.SharedKeys.v19090, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove83), (EN.Certificate.SharedKeys.v20048, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove3), (EN.Certificate.SharedKeys.v20851, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove4), (EN.Certificate.SharedKeys.v24664, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove93), (EN.Certificate.SharedKeys.v26054, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove85), (EN.Certificate.SharedKeys.v28163, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove7), (EN.Certificate.SharedKeys.v30356, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove8), (EN.Certificate.SharedKeys.v25767, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove94), (EN.Certificate.SharedKeys.v26200, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove87), (EN.Certificate.SharedKeys.v30443, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove11), (EN.Certificate.SharedKeys.v30568, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove12), (EN.Certificate.SharedKeys.v28163, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove95), (EN.Certificate.SharedKeys.v30356, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove90), (EN.Certificate.SharedKeys.v36814, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove15), (EN.Certificate.SharedKeys.v36860, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove16), (EN.Certificate.SharedKeys.v27623, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove35), (EN.Certificate.SharedKeys.v32238, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove36), (EN.Certificate.SharedKeys.v29728, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove19), (EN.Certificate.SharedKeys.v33193, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove20), (EN.Certificate.SharedKeys.v34912, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove39), (EN.Certificate.SharedKeys.v37034, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove40), (EN.Certificate.SharedKeys.v37116, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove23), (EN.Certificate.SharedKeys.v37200, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove24), (EN.Certificate.SharedKeys.v37046, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove96), (EN.Certificate.SharedKeys.v37088, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove91), (EN.Certificate.SharedKeys.v37311, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove27), (EN.Certificate.SharedKeys.v37389, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove28), (EN.Certificate.SharedKeys.v37116, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove47), (EN.Certificate.SharedKeys.v37200, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove48), (EN.Certificate.SharedKeys.v37437, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove31), (EN.Certificate.SharedKeys.v37492, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08320 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2767895) 67108864, #[(⟨6, 1749, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6892, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48053, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111594, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111988, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111991, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111998, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08322, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove0), (EN.Certificate.SharedKeys.v18438, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove1), (EN.Certificate.SharedKeys.v19132, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove2), (EN.Certificate.SharedKeys.v20048, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove3), (EN.Certificate.SharedKeys.v20851, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove4), (EN.Certificate.SharedKeys.v25767, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove5), (EN.Certificate.SharedKeys.v26200, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove6), (EN.Certificate.SharedKeys.v28163, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove7), (EN.Certificate.SharedKeys.v30356, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove8), (EN.Certificate.SharedKeys.v25858, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove9), (EN.Certificate.SharedKeys.v26309, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove10), (EN.Certificate.SharedKeys.v30443, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove11), (EN.Certificate.SharedKeys.v30568, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove12), (EN.Certificate.SharedKeys.v30443, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove13), (EN.Certificate.SharedKeys.v30568, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove14), (EN.Certificate.SharedKeys.v36814, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove15), (EN.Certificate.SharedKeys.v36860, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove16), (EN.Certificate.SharedKeys.v28438, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove17), (EN.Certificate.SharedKeys.v32601, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove18), (EN.Certificate.SharedKeys.v29728, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove19), (EN.Certificate.SharedKeys.v33193, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove20), (EN.Certificate.SharedKeys.v37046, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove116), (EN.Certificate.SharedKeys.v37088, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove115), (EN.Certificate.SharedKeys.v37116, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove23), (EN.Certificate.SharedKeys.v37200, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove24), (EN.Certificate.SharedKeys.v37224, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove105), (EN.Certificate.SharedKeys.v37249, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove104), (EN.Certificate.SharedKeys.v37311, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove27), (EN.Certificate.SharedKeys.v37389, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove28), (EN.Certificate.SharedKeys.v37311, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove29), (EN.Certificate.SharedKeys.v37389, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove30), (EN.Certificate.SharedKeys.v37437, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove31), (EN.Certificate.SharedKeys.v37492, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08320 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1240493) 16777216, #[(⟨6, 1749, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6829, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7862, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111983, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08323, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove0), (EN.Certificate.SharedKeys.v18102, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove92), (EN.Certificate.SharedKeys.v19090, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove83), (EN.Certificate.SharedKeys.v20048, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove3), (EN.Certificate.SharedKeys.v20851, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove4), (EN.Certificate.SharedKeys.v24664, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove93), (EN.Certificate.SharedKeys.v26054, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove85), (EN.Certificate.SharedKeys.v28163, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove7), (EN.Certificate.SharedKeys.v30356, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove8), (EN.Certificate.SharedKeys.v25767, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove94), (EN.Certificate.SharedKeys.v26200, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove87), (EN.Certificate.SharedKeys.v30443, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove11), (EN.Certificate.SharedKeys.v30568, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove12), (EN.Certificate.SharedKeys.v28163, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove95), (EN.Certificate.SharedKeys.v30356, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove90), (EN.Certificate.SharedKeys.v36814, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove15), (EN.Certificate.SharedKeys.v36860, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove16), (EN.Certificate.SharedKeys.v27623, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove35), (EN.Certificate.SharedKeys.v32238, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove36), (EN.Certificate.SharedKeys.v29728, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove19), (EN.Certificate.SharedKeys.v33193, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove20), (EN.Certificate.SharedKeys.v34912, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove39), (EN.Certificate.SharedKeys.v37034, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove40), (EN.Certificate.SharedKeys.v37116, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove23), (EN.Certificate.SharedKeys.v37200, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove24), (EN.Certificate.SharedKeys.v37046, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove96), (EN.Certificate.SharedKeys.v37088, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove91), (EN.Certificate.SharedKeys.v37311, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove27), (EN.Certificate.SharedKeys.v37389, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove28), (EN.Certificate.SharedKeys.v37116, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove47), (EN.Certificate.SharedKeys.v37200, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove48), (EN.Certificate.SharedKeys.v37437, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove31), (EN.Certificate.SharedKeys.v37492, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08320 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2767895) 67108864, #[(⟨6, 1749, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6892, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48053, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7862, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111988, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111991, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08322, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove0), (EN.Certificate.SharedKeys.v18438, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove1), (EN.Certificate.SharedKeys.v19132, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove2), (EN.Certificate.SharedKeys.v20048, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove3), (EN.Certificate.SharedKeys.v20851, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove4), (EN.Certificate.SharedKeys.v25767, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove5), (EN.Certificate.SharedKeys.v26200, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove6), (EN.Certificate.SharedKeys.v28163, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove7), (EN.Certificate.SharedKeys.v30356, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove8), (EN.Certificate.SharedKeys.v25858, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove9), (EN.Certificate.SharedKeys.v26309, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove10), (EN.Certificate.SharedKeys.v30443, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove11), (EN.Certificate.SharedKeys.v30568, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove12), (EN.Certificate.SharedKeys.v30443, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove13), (EN.Certificate.SharedKeys.v30568, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove14), (EN.Certificate.SharedKeys.v36814, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove15), (EN.Certificate.SharedKeys.v36860, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove16), (EN.Certificate.SharedKeys.v28438, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove17), (EN.Certificate.SharedKeys.v32601, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove18), (EN.Certificate.SharedKeys.v29728, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove19), (EN.Certificate.SharedKeys.v33193, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove20), (EN.Certificate.SharedKeys.v37046, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove116), (EN.Certificate.SharedKeys.v37088, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove115), (EN.Certificate.SharedKeys.v37116, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove23), (EN.Certificate.SharedKeys.v37200, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove24), (EN.Certificate.SharedKeys.v37224, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove105), (EN.Certificate.SharedKeys.v37249, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove104), (EN.Certificate.SharedKeys.v37311, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove27), (EN.Certificate.SharedKeys.v37389, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove28), (EN.Certificate.SharedKeys.v37311, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove29), (EN.Certificate.SharedKeys.v37389, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove30), (EN.Certificate.SharedKeys.v37437, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove31), (EN.Certificate.SharedKeys.v37492, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08320 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-15520377) 67108864, #[(⟨6, 1749, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 43888, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48756, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59065, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111981, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111982, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111983, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111988, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111991, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111998, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08321, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove0), (EN.Certificate.SharedKeys.v25975, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove33), (EN.Certificate.SharedKeys.v32071, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove34), (EN.Certificate.SharedKeys.v27623, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove35), (EN.Certificate.SharedKeys.v32238, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove36), (EN.Certificate.SharedKeys.v28438, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove17), (EN.Certificate.SharedKeys.v32601, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove18), (EN.Certificate.SharedKeys.v29728, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove19), (EN.Certificate.SharedKeys.v33193, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove20), (EN.Certificate.SharedKeys.v27623, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove37), (EN.Certificate.SharedKeys.v32238, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove38), (EN.Certificate.SharedKeys.v34912, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove39), (EN.Certificate.SharedKeys.v37034, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove40), (EN.Certificate.SharedKeys.v37046, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove116), (EN.Certificate.SharedKeys.v37088, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove115), (EN.Certificate.SharedKeys.v37116, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove23), (EN.Certificate.SharedKeys.v37200, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove24), (EN.Certificate.SharedKeys.v28438, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove41), (EN.Certificate.SharedKeys.v32601, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove42), (EN.Certificate.SharedKeys.v37046, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove96), (EN.Certificate.SharedKeys.v37088, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove91), (EN.Certificate.SharedKeys.v37224, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove105), (EN.Certificate.SharedKeys.v37249, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove104), (EN.Certificate.SharedKeys.v37311, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove27), (EN.Certificate.SharedKeys.v37389, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove28), (EN.Certificate.SharedKeys.v29728, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove45), (EN.Certificate.SharedKeys.v33193, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove46), (EN.Certificate.SharedKeys.v37116, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove47), (EN.Certificate.SharedKeys.v37200, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove48), (EN.Certificate.SharedKeys.v37311, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove29), (EN.Certificate.SharedKeys.v37389, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove30), (EN.Certificate.SharedKeys.v37437, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove31), (EN.Certificate.SharedKeys.v37492, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02697 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-232085) 67108864, #[(⟨5, 221, 2, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 2, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1749, 7, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02698, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove49), (EN.Certificate.SharedKeys.v08331, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove50), (EN.Certificate.SharedKeys.v09944, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove51), (EN.Certificate.SharedKeys.v10042, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove52), (EN.Certificate.SharedKeys.v13117, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove53), (EN.Certificate.SharedKeys.v10352, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove101), (EN.Certificate.SharedKeys.v11186, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove55), (EN.Certificate.SharedKeys.v13575, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove56), (EN.Certificate.SharedKeys.v13948, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove57), (EN.Certificate.SharedKeys.v10286, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove102), (EN.Certificate.SharedKeys.v13475, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove106), (EN.Certificate.SharedKeys.v11213, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove60), (EN.Certificate.SharedKeys.v13980, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove61), (EN.Certificate.SharedKeys.v14664, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove117), (EN.Certificate.SharedKeys.v14846, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove63), (EN.Certificate.SharedKeys.v14864, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove64), (EN.Certificate.SharedKeys.v15096, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove65)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02697 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (647581) 67108864, #[(⟨5, 221, 2, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 2, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02712, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove49), (EN.Certificate.SharedKeys.v05576, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove66), (EN.Certificate.SharedKeys.v07673, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove67), (EN.Certificate.SharedKeys.v07804, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove68), (EN.Certificate.SharedKeys.v10573, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove69), (EN.Certificate.SharedKeys.v09640, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove108), (EN.Certificate.SharedKeys.v10650, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove71), (EN.Certificate.SharedKeys.v12909, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove72), (EN.Certificate.SharedKeys.v13763, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove73), (EN.Certificate.SharedKeys.v09944, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove51), (EN.Certificate.SharedKeys.v13117, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove53), (EN.Certificate.SharedKeys.v11186, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove55), (EN.Certificate.SharedKeys.v13948, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove57), (EN.Certificate.SharedKeys.v13475, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove106), (EN.Certificate.SharedKeys.v13980, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove61), (EN.Certificate.SharedKeys.v14846, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove63), (EN.Certificate.SharedKeys.v15096, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove65)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09824
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09840

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02697 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (2059) 4194304, #[(⟨5, 221, 2, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 2, 7, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 762, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02703, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove49), (EN.Certificate.SharedKeys.v06287, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove74), (EN.Certificate.SharedKeys.v07804, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove68), (EN.Certificate.SharedKeys.v09721, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove75), (EN.Certificate.SharedKeys.v10573, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove69), (EN.Certificate.SharedKeys.v12523, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove118), (EN.Certificate.SharedKeys.v12909, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove72), (EN.Certificate.SharedKeys.v12973, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove77), (EN.Certificate.SharedKeys.v13763, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove73), (EN.Certificate.SharedKeys.v10352, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove101), (EN.Certificate.SharedKeys.v11186, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove55), (EN.Certificate.SharedKeys.v13575, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove56), (EN.Certificate.SharedKeys.v13948, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove57), (EN.Certificate.SharedKeys.v14664, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove117), (EN.Certificate.SharedKeys.v14846, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove63), (EN.Certificate.SharedKeys.v14864, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove64), (EN.Certificate.SharedKeys.v15096, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove65)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02697 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (673265) 67108864, #[(⟨5, 221, 2, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 2, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 701, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02707, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove49), (EN.Certificate.SharedKeys.v05660, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove78), (EN.Certificate.SharedKeys.v07673, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove67), (EN.Certificate.SharedKeys.v09721, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove75), (EN.Certificate.SharedKeys.v10573, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove69), (EN.Certificate.SharedKeys.v07831, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove79), (EN.Certificate.SharedKeys.v10650, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove71), (EN.Certificate.SharedKeys.v12973, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove77), (EN.Certificate.SharedKeys.v13763, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove73), (EN.Certificate.SharedKeys.v10042, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove52), (EN.Certificate.SharedKeys.v13117, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove53), (EN.Certificate.SharedKeys.v13575, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove56), (EN.Certificate.SharedKeys.v13948, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove57), (EN.Certificate.SharedKeys.v11213, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove60), (EN.Certificate.SharedKeys.v13980, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove61), (EN.Certificate.SharedKeys.v14864, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove64), (EN.Certificate.SharedKeys.v15096, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove65)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02697 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-5318867) 67108864, #[(⟨5, 221, 2, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 2, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 762, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02700, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove49), (EN.Certificate.SharedKeys.v06217, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove80), (EN.Certificate.SharedKeys.v09640, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove108), (EN.Certificate.SharedKeys.v07831, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove79), (EN.Certificate.SharedKeys.v10650, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove71), (EN.Certificate.SharedKeys.v12523, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove118), (EN.Certificate.SharedKeys.v12909, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove72), (EN.Certificate.SharedKeys.v12973, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove77), (EN.Certificate.SharedKeys.v13763, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove73), (EN.Certificate.SharedKeys.v10286, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove102), (EN.Certificate.SharedKeys.v13475, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove106), (EN.Certificate.SharedKeys.v11213, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove60), (EN.Certificate.SharedKeys.v13980, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove61), (EN.Certificate.SharedKeys.v14664, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove117), (EN.Certificate.SharedKeys.v14846, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove63), (EN.Certificate.SharedKeys.v14864, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove64), (EN.Certificate.SharedKeys.v15096, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove65)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08325 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2110619) 67108864, #[(⟨6, 1749, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 7, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08331, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove81), (EN.Certificate.SharedKeys.v17696, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove82), (EN.Certificate.SharedKeys.v19091, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove83), (EN.Certificate.SharedKeys.v19136, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove2), (EN.Certificate.SharedKeys.v20852, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove4), (EN.Certificate.SharedKeys.v19096, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove84), (EN.Certificate.SharedKeys.v26056, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove85), (EN.Certificate.SharedKeys.v26205, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove6), (EN.Certificate.SharedKeys.v30357, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove8), (EN.Certificate.SharedKeys.v19129, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove86), (EN.Certificate.SharedKeys.v26196, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove87), (EN.Certificate.SharedKeys.v26304, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove88), (EN.Certificate.SharedKeys.v30567, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove12), (EN.Certificate.SharedKeys.v20855, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove89), (EN.Certificate.SharedKeys.v30361, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove90), (EN.Certificate.SharedKeys.v30580, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove14), (EN.Certificate.SharedKeys.v36861, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove16), (EN.Certificate.SharedKeys.v32072, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove34), (EN.Certificate.SharedKeys.v32239, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove36), (EN.Certificate.SharedKeys.v32609, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove18), (EN.Certificate.SharedKeys.v33194, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove20), (EN.Certificate.SharedKeys.v32245, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove38), (EN.Certificate.SharedKeys.v37035, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove40), (EN.Certificate.SharedKeys.v37090, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove115), (EN.Certificate.SharedKeys.v37201, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove24), (EN.Certificate.SharedKeys.v32598, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove42), (EN.Certificate.SharedKeys.v37086, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove91), (EN.Certificate.SharedKeys.v37246, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove109), (EN.Certificate.SharedKeys.v37390, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove28), (EN.Certificate.SharedKeys.v33207, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove46), (EN.Certificate.SharedKeys.v37203, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove48), (EN.Certificate.SharedKeys.v37392, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove30), (EN.Certificate.SharedKeys.v37493, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08325 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (66245) 33554432, #[(⟨6, 1749, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 7, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08330, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove81), (EN.Certificate.SharedKeys.v18103, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove92), (EN.Certificate.SharedKeys.v19091, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove83), (EN.Certificate.SharedKeys.v20049, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove3), (EN.Certificate.SharedKeys.v20852, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove4), (EN.Certificate.SharedKeys.v24667, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove93), (EN.Certificate.SharedKeys.v26056, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove85), (EN.Certificate.SharedKeys.v28165, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove7), (EN.Certificate.SharedKeys.v30357, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove8), (EN.Certificate.SharedKeys.v25763, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove94), (EN.Certificate.SharedKeys.v26196, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove87), (EN.Certificate.SharedKeys.v30441, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove11), (EN.Certificate.SharedKeys.v30567, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove12), (EN.Certificate.SharedKeys.v28171, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove95), (EN.Certificate.SharedKeys.v30361, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove90), (EN.Certificate.SharedKeys.v36815, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove15), (EN.Certificate.SharedKeys.v36861, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove16), (EN.Certificate.SharedKeys.v27624, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove35), (EN.Certificate.SharedKeys.v32239, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove36), (EN.Certificate.SharedKeys.v29729, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove19), (EN.Certificate.SharedKeys.v33194, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove20), (EN.Certificate.SharedKeys.v34915, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove39), (EN.Certificate.SharedKeys.v37035, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove40), (EN.Certificate.SharedKeys.v37117, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove23), (EN.Certificate.SharedKeys.v37201, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove24), (EN.Certificate.SharedKeys.v37044, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove96), (EN.Certificate.SharedKeys.v37086, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove91), (EN.Certificate.SharedKeys.v37312, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove27), (EN.Certificate.SharedKeys.v37390, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove28), (EN.Certificate.SharedKeys.v37122, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove47), (EN.Certificate.SharedKeys.v37203, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove48), (EN.Certificate.SharedKeys.v37438, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove31), (EN.Certificate.SharedKeys.v37493, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08325 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (537857) 67108864, #[(⟨6, 1749, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 7, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6892, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111988, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08329, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove81), (EN.Certificate.SharedKeys.v18445, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove1), (EN.Certificate.SharedKeys.v19136, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove2), (EN.Certificate.SharedKeys.v20049, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove3), (EN.Certificate.SharedKeys.v20852, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove4), (EN.Certificate.SharedKeys.v25772, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove5), (EN.Certificate.SharedKeys.v26205, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove6), (EN.Certificate.SharedKeys.v28165, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove7), (EN.Certificate.SharedKeys.v30357, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove8), (EN.Certificate.SharedKeys.v25853, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove97), (EN.Certificate.SharedKeys.v26304, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove88), (EN.Certificate.SharedKeys.v30441, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove11), (EN.Certificate.SharedKeys.v30567, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove12), (EN.Certificate.SharedKeys.v30451, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove13), (EN.Certificate.SharedKeys.v30580, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove14), (EN.Certificate.SharedKeys.v36815, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove15), (EN.Certificate.SharedKeys.v36861, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove16), (EN.Certificate.SharedKeys.v28453, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove17), (EN.Certificate.SharedKeys.v32609, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove18), (EN.Certificate.SharedKeys.v29729, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove19), (EN.Certificate.SharedKeys.v33194, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove20), (EN.Certificate.SharedKeys.v37052, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove116), (EN.Certificate.SharedKeys.v37090, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove115), (EN.Certificate.SharedKeys.v37117, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove23), (EN.Certificate.SharedKeys.v37201, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove24), (EN.Certificate.SharedKeys.v37221, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove110), (EN.Certificate.SharedKeys.v37246, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove109), (EN.Certificate.SharedKeys.v37312, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove27), (EN.Certificate.SharedKeys.v37390, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove28), (EN.Certificate.SharedKeys.v37314, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove29), (EN.Certificate.SharedKeys.v37392, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove30), (EN.Certificate.SharedKeys.v37438, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove31), (EN.Certificate.SharedKeys.v37493, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08325 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-215911) 67108864, #[(⟨6, 1749, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 7, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6829, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08328, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove81), (EN.Certificate.SharedKeys.v18117, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove98), (EN.Certificate.SharedKeys.v19096, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove84), (EN.Certificate.SharedKeys.v24667, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove93), (EN.Certificate.SharedKeys.v26056, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove85), (EN.Certificate.SharedKeys.v25772, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove5), (EN.Certificate.SharedKeys.v26205, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove6), (EN.Certificate.SharedKeys.v28165, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove7), (EN.Certificate.SharedKeys.v30357, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove8), (EN.Certificate.SharedKeys.v20054, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove99), (EN.Certificate.SharedKeys.v20855, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove89), (EN.Certificate.SharedKeys.v28171, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove95), (EN.Certificate.SharedKeys.v30361, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove90), (EN.Certificate.SharedKeys.v30451, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove13), (EN.Certificate.SharedKeys.v30580, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove14), (EN.Certificate.SharedKeys.v36815, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove15), (EN.Certificate.SharedKeys.v36861, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove16), (EN.Certificate.SharedKeys.v27627, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove111), (EN.Certificate.SharedKeys.v32245, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove38), (EN.Certificate.SharedKeys.v34915, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove39), (EN.Certificate.SharedKeys.v37035, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove40), (EN.Certificate.SharedKeys.v37052, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove116), (EN.Certificate.SharedKeys.v37090, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove115), (EN.Certificate.SharedKeys.v37117, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove23), (EN.Certificate.SharedKeys.v37201, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove24), (EN.Certificate.SharedKeys.v29740, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove45), (EN.Certificate.SharedKeys.v33207, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove46), (EN.Certificate.SharedKeys.v37122, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove47), (EN.Certificate.SharedKeys.v37203, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove48), (EN.Certificate.SharedKeys.v37314, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove29), (EN.Certificate.SharedKeys.v37392, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove30), (EN.Certificate.SharedKeys.v37438, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove31), (EN.Certificate.SharedKeys.v37493, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08325 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (1284159) 33554432, #[(⟨6, 1749, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6892, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111988, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08327, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove81), (EN.Certificate.SharedKeys.v18432, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove100), (EN.Certificate.SharedKeys.v19129, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove86), (EN.Certificate.SharedKeys.v25763, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove94), (EN.Certificate.SharedKeys.v26196, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove87), (EN.Certificate.SharedKeys.v25853, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove97), (EN.Certificate.SharedKeys.v26304, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove88), (EN.Certificate.SharedKeys.v30441, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove11), (EN.Certificate.SharedKeys.v30567, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove12), (EN.Certificate.SharedKeys.v20054, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove99), (EN.Certificate.SharedKeys.v20855, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove89), (EN.Certificate.SharedKeys.v28171, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove95), (EN.Certificate.SharedKeys.v30361, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove90), (EN.Certificate.SharedKeys.v30451, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove13), (EN.Certificate.SharedKeys.v30580, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove14), (EN.Certificate.SharedKeys.v36815, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove15), (EN.Certificate.SharedKeys.v36861, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove16), (EN.Certificate.SharedKeys.v28435, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove41), (EN.Certificate.SharedKeys.v32598, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove42), (EN.Certificate.SharedKeys.v37044, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove96), (EN.Certificate.SharedKeys.v37086, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove91), (EN.Certificate.SharedKeys.v37221, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove110), (EN.Certificate.SharedKeys.v37246, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove109), (EN.Certificate.SharedKeys.v37312, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove27), (EN.Certificate.SharedKeys.v37390, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove28), (EN.Certificate.SharedKeys.v29740, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove45), (EN.Certificate.SharedKeys.v33207, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove46), (EN.Certificate.SharedKeys.v37122, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove47), (EN.Certificate.SharedKeys.v37203, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove48), (EN.Certificate.SharedKeys.v37314, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove29), (EN.Certificate.SharedKeys.v37392, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove30), (EN.Certificate.SharedKeys.v37438, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove31), (EN.Certificate.SharedKeys.v37493, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08325 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (3495455) 67108864, #[(⟨6, 1749, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 7, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 43888, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111988, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08326, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove81), (EN.Certificate.SharedKeys.v25977, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove33), (EN.Certificate.SharedKeys.v32072, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove34), (EN.Certificate.SharedKeys.v27624, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove35), (EN.Certificate.SharedKeys.v32239, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove36), (EN.Certificate.SharedKeys.v28453, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove17), (EN.Certificate.SharedKeys.v32609, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove18), (EN.Certificate.SharedKeys.v29729, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove19), (EN.Certificate.SharedKeys.v33194, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove20), (EN.Certificate.SharedKeys.v27627, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove111), (EN.Certificate.SharedKeys.v32245, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove38), (EN.Certificate.SharedKeys.v34915, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove39), (EN.Certificate.SharedKeys.v37035, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove40), (EN.Certificate.SharedKeys.v37052, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove116), (EN.Certificate.SharedKeys.v37090, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove115), (EN.Certificate.SharedKeys.v37117, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove23), (EN.Certificate.SharedKeys.v37201, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove24), (EN.Certificate.SharedKeys.v28435, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove41), (EN.Certificate.SharedKeys.v32598, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove42), (EN.Certificate.SharedKeys.v37044, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove96), (EN.Certificate.SharedKeys.v37086, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove91), (EN.Certificate.SharedKeys.v37221, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove110), (EN.Certificate.SharedKeys.v37246, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove109), (EN.Certificate.SharedKeys.v37312, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove27), (EN.Certificate.SharedKeys.v37390, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove28), (EN.Certificate.SharedKeys.v29740, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove45), (EN.Certificate.SharedKeys.v33207, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove46), (EN.Certificate.SharedKeys.v37122, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove47), (EN.Certificate.SharedKeys.v37203, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove48), (EN.Certificate.SharedKeys.v37314, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove29), (EN.Certificate.SharedKeys.v37392, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove30), (EN.Certificate.SharedKeys.v37438, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove31), (EN.Certificate.SharedKeys.v37493, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02773 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1153091) 67108864, #[(⟨5, 221, 7, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 7, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1749, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1916, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5950, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7100, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02774, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove49), (EN.Certificate.SharedKeys.v08336, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove50), (EN.Certificate.SharedKeys.v10049, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove51), (EN.Certificate.SharedKeys.v10049, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove52), (EN.Certificate.SharedKeys.v13129, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove53), (EN.Certificate.SharedKeys.v10312, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove101), (EN.Certificate.SharedKeys.v11233, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove55), (EN.Certificate.SharedKeys.v13569, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove112), (EN.Certificate.SharedKeys.v14008, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove57), (EN.Certificate.SharedKeys.v10312, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove102), (EN.Certificate.SharedKeys.v13569, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove106), (EN.Certificate.SharedKeys.v11233, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove60), (EN.Certificate.SharedKeys.v14008, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove61), (EN.Certificate.SharedKeys.v14653, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove119), (EN.Certificate.SharedKeys.v14871, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove63), (EN.Certificate.SharedKeys.v14871, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove64), (EN.Certificate.SharedKeys.v15122, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove65)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02773 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-267739) 67108864, #[(⟨5, 221, 7, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 7, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 701, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1883, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02780, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove103), (EN.Certificate.SharedKeys.v05681, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove66), (EN.Certificate.SharedKeys.v07708, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove67), (EN.Certificate.SharedKeys.v07844, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove68), (EN.Certificate.SharedKeys.v10720, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove69), (EN.Certificate.SharedKeys.v09708, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove108), (EN.Certificate.SharedKeys.v10720, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove71), (EN.Certificate.SharedKeys.v13005, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove72), (EN.Certificate.SharedKeys.v13822, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove73), (EN.Certificate.SharedKeys.v10049, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove51), (EN.Certificate.SharedKeys.v13129, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove53), (EN.Certificate.SharedKeys.v11233, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove55), (EN.Certificate.SharedKeys.v14008, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove57), (EN.Certificate.SharedKeys.v13569, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove106), (EN.Certificate.SharedKeys.v14008, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove61), (EN.Certificate.SharedKeys.v14871, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove63), (EN.Certificate.SharedKeys.v15122, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove65)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02773 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-230383) 67108864, #[(⟨5, 221, 7, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 7, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6011, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02776, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove103), (EN.Certificate.SharedKeys.v06259, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove74), (EN.Certificate.SharedKeys.v07844, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove68), (EN.Certificate.SharedKeys.v09708, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove114), (EN.Certificate.SharedKeys.v10720, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove69), (EN.Certificate.SharedKeys.v12518, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove120), (EN.Certificate.SharedKeys.v13005, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove72), (EN.Certificate.SharedKeys.v13005, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove77), (EN.Certificate.SharedKeys.v13822, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove73), (EN.Certificate.SharedKeys.v10312, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove101), (EN.Certificate.SharedKeys.v11233, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove55), (EN.Certificate.SharedKeys.v13569, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove112), (EN.Certificate.SharedKeys.v14008, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove57), (EN.Certificate.SharedKeys.v14653, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove119), (EN.Certificate.SharedKeys.v14871, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove63), (EN.Certificate.SharedKeys.v14871, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove64), (EN.Certificate.SharedKeys.v15122, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove65)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02773 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-267739) 67108864, #[(⟨5, 221, 7, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 7, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 701, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 958, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02780, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove103), (EN.Certificate.SharedKeys.v05681, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove66), (EN.Certificate.SharedKeys.v07708, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove67), (EN.Certificate.SharedKeys.v07844, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove68), (EN.Certificate.SharedKeys.v10720, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove69), (EN.Certificate.SharedKeys.v09708, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove108), (EN.Certificate.SharedKeys.v10720, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove71), (EN.Certificate.SharedKeys.v13005, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove72), (EN.Certificate.SharedKeys.v13822, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove73), (EN.Certificate.SharedKeys.v10049, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove51), (EN.Certificate.SharedKeys.v13129, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove53), (EN.Certificate.SharedKeys.v11233, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove55), (EN.Certificate.SharedKeys.v14008, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove57), (EN.Certificate.SharedKeys.v13569, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove106), (EN.Certificate.SharedKeys.v14008, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove61), (EN.Certificate.SharedKeys.v14871, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove63), (EN.Certificate.SharedKeys.v15122, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove65)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02773 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-230383) 67108864, #[(⟨5, 221, 7, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 221, 7, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 958, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02776, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove103), (EN.Certificate.SharedKeys.v06259, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove74), (EN.Certificate.SharedKeys.v07844, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove68), (EN.Certificate.SharedKeys.v09708, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove114), (EN.Certificate.SharedKeys.v10720, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove69), (EN.Certificate.SharedKeys.v12518, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove120), (EN.Certificate.SharedKeys.v13005, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove72), (EN.Certificate.SharedKeys.v13005, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove77), (EN.Certificate.SharedKeys.v13822, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove73), (EN.Certificate.SharedKeys.v10312, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove101), (EN.Certificate.SharedKeys.v11233, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove55), (EN.Certificate.SharedKeys.v13569, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove112), (EN.Certificate.SharedKeys.v14008, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove57), (EN.Certificate.SharedKeys.v14653, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove119), (EN.Certificate.SharedKeys.v14871, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove63), (EN.Certificate.SharedKeys.v14871, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove64), (EN.Certificate.SharedKeys.v15122, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove65)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08332 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (196157) 8388608, #[(⟨6, 1749, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15277, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43900, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111595, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48756, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111979, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111983, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111989, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08336, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove0), (EN.Certificate.SharedKeys.v17697, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove82), (EN.Certificate.SharedKeys.v19097, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove83), (EN.Certificate.SharedKeys.v19133, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove2), (EN.Certificate.SharedKeys.v20856, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove4), (EN.Certificate.SharedKeys.v19097, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove84), (EN.Certificate.SharedKeys.v26060, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove85), (EN.Certificate.SharedKeys.v26201, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove6), (EN.Certificate.SharedKeys.v30363, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove8), (EN.Certificate.SharedKeys.v19133, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove86), (EN.Certificate.SharedKeys.v26201, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove87), (EN.Certificate.SharedKeys.v26303, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove10), (EN.Certificate.SharedKeys.v30579, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove12), (EN.Certificate.SharedKeys.v20856, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove89), (EN.Certificate.SharedKeys.v30363, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove90), (EN.Certificate.SharedKeys.v30579, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove14), (EN.Certificate.SharedKeys.v36862, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove16), (EN.Certificate.SharedKeys.v32075, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove34), (EN.Certificate.SharedKeys.v32250, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove36), (EN.Certificate.SharedKeys.v32606, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove18), (EN.Certificate.SharedKeys.v33212, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove20), (EN.Certificate.SharedKeys.v32250, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove38), (EN.Certificate.SharedKeys.v37036, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove40), (EN.Certificate.SharedKeys.v37089, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove115), (EN.Certificate.SharedKeys.v37204, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove24), (EN.Certificate.SharedKeys.v32606, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove42), (EN.Certificate.SharedKeys.v37089, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove91), (EN.Certificate.SharedKeys.v37245, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove104), (EN.Certificate.SharedKeys.v37393, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove28), (EN.Certificate.SharedKeys.v33212, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove46), (EN.Certificate.SharedKeys.v37204, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove48), (EN.Certificate.SharedKeys.v37393, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove30), (EN.Certificate.SharedKeys.v37494, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08332 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1380099) 67108864, #[(⟨6, 1749, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6829, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43878, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111983, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111980, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08335, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove0), (EN.Certificate.SharedKeys.v18118, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove92), (EN.Certificate.SharedKeys.v19097, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove83), (EN.Certificate.SharedKeys.v20057, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove3), (EN.Certificate.SharedKeys.v20856, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove4), (EN.Certificate.SharedKeys.v24674, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove93), (EN.Certificate.SharedKeys.v26060, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove85), (EN.Certificate.SharedKeys.v28180, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove7), (EN.Certificate.SharedKeys.v30363, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove8), (EN.Certificate.SharedKeys.v25768, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove94), (EN.Certificate.SharedKeys.v26201, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove87), (EN.Certificate.SharedKeys.v30449, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove11), (EN.Certificate.SharedKeys.v30579, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove12), (EN.Certificate.SharedKeys.v28180, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove95), (EN.Certificate.SharedKeys.v30363, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove90), (EN.Certificate.SharedKeys.v36816, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove15), (EN.Certificate.SharedKeys.v36862, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove16), (EN.Certificate.SharedKeys.v27631, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove121), (EN.Certificate.SharedKeys.v32250, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove36), (EN.Certificate.SharedKeys.v29744, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove19), (EN.Certificate.SharedKeys.v33212, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove20), (EN.Certificate.SharedKeys.v34926, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove39), (EN.Certificate.SharedKeys.v37036, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove40), (EN.Certificate.SharedKeys.v37125, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove23), (EN.Certificate.SharedKeys.v37204, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove24), (EN.Certificate.SharedKeys.v37051, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove96), (EN.Certificate.SharedKeys.v37089, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove91), (EN.Certificate.SharedKeys.v37315, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove27), (EN.Certificate.SharedKeys.v37393, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove28), (EN.Certificate.SharedKeys.v37125, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove47), (EN.Certificate.SharedKeys.v37204, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove48), (EN.Certificate.SharedKeys.v37439, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove31), (EN.Certificate.SharedKeys.v37494, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09840
end
