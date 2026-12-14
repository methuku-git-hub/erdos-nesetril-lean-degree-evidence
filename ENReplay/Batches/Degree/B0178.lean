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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows11328
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789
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
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P048
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791
public import ENReplay.Keys.P026
public import ENReplay.Keys.P050

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows11392

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09338 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-193213) 33554432, #[(⟨6, 1789, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39659, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09340, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v22566, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove113), (EN.Certificate.SharedKeys.v23064, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove42), (EN.Certificate.SharedKeys.v26705, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove70), (EN.Certificate.SharedKeys.v27183, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove43), (EN.Certificate.SharedKeys.v26883, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove84), (EN.Certificate.SharedKeys.v27229, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove117), (EN.Certificate.SharedKeys.v31081, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove71), (EN.Certificate.SharedKeys.v31236, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove45), (EN.Certificate.SharedKeys.v28934, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove91), (EN.Certificate.SharedKeys.v30619, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove46), (EN.Certificate.SharedKeys.v35647, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove72), (EN.Certificate.SharedKeys.v36950, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove47), (EN.Certificate.SharedKeys.v36894, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove125), (EN.Certificate.SharedKeys.v36980, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove121), (EN.Certificate.SharedKeys.v38058, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove73), (EN.Certificate.SharedKeys.v38103, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v38515, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove95), (EN.Certificate.SharedKeys.v38605, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove58), (EN.Certificate.SharedKeys.v39340, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove78), (EN.Certificate.SharedKeys.v39431, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove59), (EN.Certificate.SharedKeys.v39507, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove88), (EN.Certificate.SharedKeys.v39598, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove60), (EN.Certificate.SharedKeys.v40090, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove79), (EN.Certificate.SharedKeys.v40195, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40408, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove93), (EN.Certificate.SharedKeys.v40463, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove62), (EN.Certificate.SharedKeys.v40581, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove80), (EN.Certificate.SharedKeys.v40622, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40655, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove127), (EN.Certificate.SharedKeys.v40692, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove123), (EN.Certificate.SharedKeys.v40755, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40831, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09338 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3408807) 67108864, #[(⟨6, 1789, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58997, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09339, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v34744, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove96), (EN.Certificate.SharedKeys.v34828, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove50), (EN.Certificate.SharedKeys.v34988, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove74), (EN.Certificate.SharedKeys.v35337, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove51), (EN.Certificate.SharedKeys.v35213, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove126), (EN.Certificate.SharedKeys.v35388, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove122), (EN.Certificate.SharedKeys.v35951, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove75), (EN.Certificate.SharedKeys.v36085, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove53), (EN.Certificate.SharedKeys.v38504, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove92), (EN.Certificate.SharedKeys.v38603, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove54), (EN.Certificate.SharedKeys.v39338, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove76), (EN.Certificate.SharedKeys.v39429, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove55), (EN.Certificate.SharedKeys.v39509, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove87), (EN.Certificate.SharedKeys.v39600, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove56), (EN.Certificate.SharedKeys.v40088, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove77), (EN.Certificate.SharedKeys.v40193, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v38515, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove95), (EN.Certificate.SharedKeys.v38605, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove58), (EN.Certificate.SharedKeys.v39340, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove78), (EN.Certificate.SharedKeys.v39431, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove59), (EN.Certificate.SharedKeys.v39507, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove88), (EN.Certificate.SharedKeys.v39598, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove60), (EN.Certificate.SharedKeys.v40090, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove79), (EN.Certificate.SharedKeys.v40195, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40408, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove93), (EN.Certificate.SharedKeys.v40463, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove62), (EN.Certificate.SharedKeys.v40581, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove80), (EN.Certificate.SharedKeys.v40622, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40655, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove127), (EN.Certificate.SharedKeys.v40692, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove123), (EN.Certificate.SharedKeys.v40755, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40831, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03604 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-701933) 33554432, #[(⟨5, 495, 5, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1789, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15871, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03605, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove0), (EN.Certificate.SharedKeys.v09351, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove1), (EN.Certificate.SharedKeys.v11473, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove2), (EN.Certificate.SharedKeys.v13727, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove3), (EN.Certificate.SharedKeys.v15073, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove4), (EN.Certificate.SharedKeys.v13825, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove5), (EN.Certificate.SharedKeys.v15124, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove6), (EN.Certificate.SharedKeys.v15201, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove128), (EN.Certificate.SharedKeys.v15679, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove8), (EN.Certificate.SharedKeys.v11530, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove9), (EN.Certificate.SharedKeys.v11885, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove10), (EN.Certificate.SharedKeys.v15131, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove104), (EN.Certificate.SharedKeys.v15636, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove12), (EN.Certificate.SharedKeys.v15202, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove100), (EN.Certificate.SharedKeys.v15680, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove14), (EN.Certificate.SharedKeys.v15800, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove102), (EN.Certificate.SharedKeys.v15876, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03604 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-626121) 67108864, #[(⟨5, 495, 5, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 495, 5, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03613, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove0), (EN.Certificate.SharedKeys.v08525, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove17), (EN.Certificate.SharedKeys.v11423, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove18), (EN.Certificate.SharedKeys.v11470, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove19), (EN.Certificate.SharedKeys.v11883, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove20), (EN.Certificate.SharedKeys.v11425, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove21), (EN.Certificate.SharedKeys.v15047, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove22), (EN.Certificate.SharedKeys.v15072, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove23), (EN.Certificate.SharedKeys.v15633, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove24), (EN.Certificate.SharedKeys.v11473, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove2), (EN.Certificate.SharedKeys.v15073, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove4), (EN.Certificate.SharedKeys.v15124, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove6), (EN.Certificate.SharedKeys.v15679, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove8), (EN.Certificate.SharedKeys.v11885, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove10), (EN.Certificate.SharedKeys.v15636, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove12), (EN.Certificate.SharedKeys.v15680, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove14), (EN.Certificate.SharedKeys.v15876, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03604 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-421081) 33554432, #[(⟨5, 495, 5, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03607, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove0), (EN.Certificate.SharedKeys.v09221, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove25), (EN.Certificate.SharedKeys.v11425, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove21), (EN.Certificate.SharedKeys.v13625, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove26), (EN.Certificate.SharedKeys.v15047, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove22), (EN.Certificate.SharedKeys.v13725, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove27), (EN.Certificate.SharedKeys.v15072, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove23), (EN.Certificate.SharedKeys.v15128, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove129), (EN.Certificate.SharedKeys.v15633, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove24), (EN.Certificate.SharedKeys.v11530, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove9), (EN.Certificate.SharedKeys.v11885, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove10), (EN.Certificate.SharedKeys.v15131, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove104), (EN.Certificate.SharedKeys.v15636, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove12), (EN.Certificate.SharedKeys.v15202, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove100), (EN.Certificate.SharedKeys.v15680, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove14), (EN.Certificate.SharedKeys.v15800, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove102), (EN.Certificate.SharedKeys.v15876, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03604 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-37867) 8388608, #[(⟨5, 495, 5, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 495, 5, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03610, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove29), (EN.Certificate.SharedKeys.v09219, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove30), (EN.Certificate.SharedKeys.v11423, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove18), (EN.Certificate.SharedKeys.v11527, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove31), (EN.Certificate.SharedKeys.v11883, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove20), (EN.Certificate.SharedKeys.v13625, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove26), (EN.Certificate.SharedKeys.v15047, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove22), (EN.Certificate.SharedKeys.v15128, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove129), (EN.Certificate.SharedKeys.v15633, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove24), (EN.Certificate.SharedKeys.v13727, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove3), (EN.Certificate.SharedKeys.v15073, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove4), (EN.Certificate.SharedKeys.v15201, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove128), (EN.Certificate.SharedKeys.v15679, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove8), (EN.Certificate.SharedKeys.v15131, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove104), (EN.Certificate.SharedKeys.v15636, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove12), (EN.Certificate.SharedKeys.v15800, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove102), (EN.Certificate.SharedKeys.v15876, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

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
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03604 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-453687) 67108864, #[(⟨5, 495, 5, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 495, 5, 5, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03609, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove0), (EN.Certificate.SharedKeys.v09347, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove32), (EN.Certificate.SharedKeys.v11470, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove19), (EN.Certificate.SharedKeys.v11527, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove31), (EN.Certificate.SharedKeys.v11883, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove20), (EN.Certificate.SharedKeys.v13725, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove27), (EN.Certificate.SharedKeys.v15072, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove23), (EN.Certificate.SharedKeys.v15128, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove129), (EN.Certificate.SharedKeys.v15633, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove24), (EN.Certificate.SharedKeys.v13825, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove5), (EN.Certificate.SharedKeys.v15124, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove6), (EN.Certificate.SharedKeys.v15201, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove128), (EN.Certificate.SharedKeys.v15679, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove8), (EN.Certificate.SharedKeys.v15202, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove100), (EN.Certificate.SharedKeys.v15680, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove14), (EN.Certificate.SharedKeys.v15800, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove102), (EN.Certificate.SharedKeys.v15876, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09345 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2292373) 67108864, #[(⟨6, 1789, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09351, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v17893, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove34), (EN.Certificate.SharedKeys.v19800, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove35), (EN.Certificate.SharedKeys.v19835, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove36), (EN.Certificate.SharedKeys.v21066, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove37), (EN.Certificate.SharedKeys.v23061, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove38), (EN.Certificate.SharedKeys.v27190, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove39), (EN.Certificate.SharedKeys.v27223, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove116), (EN.Certificate.SharedKeys.v31239, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove41), (EN.Certificate.SharedKeys.v23075, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove42), (EN.Certificate.SharedKeys.v27195, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove43), (EN.Certificate.SharedKeys.v27230, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove117), (EN.Certificate.SharedKeys.v31243, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove45), (EN.Certificate.SharedKeys.v30622, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove46), (EN.Certificate.SharedKeys.v36962, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove47), (EN.Certificate.SharedKeys.v36976, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove105), (EN.Certificate.SharedKeys.v38104, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v34830, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove50), (EN.Certificate.SharedKeys.v35339, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove51), (EN.Certificate.SharedKeys.v35385, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove52), (EN.Certificate.SharedKeys.v36090, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove53), (EN.Certificate.SharedKeys.v38607, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove54), (EN.Certificate.SharedKeys.v39433, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove55), (EN.Certificate.SharedKeys.v39595, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove56), (EN.Certificate.SharedKeys.v40197, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v38609, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove58), (EN.Certificate.SharedKeys.v39435, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove59), (EN.Certificate.SharedKeys.v39599, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove60), (EN.Certificate.SharedKeys.v40199, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40464, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove62), (EN.Certificate.SharedKeys.v40623, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40689, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove106), (EN.Certificate.SharedKeys.v40832, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09345 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-179443) 16777216, #[(⟨6, 1789, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09350, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v18918, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove66), (EN.Certificate.SharedKeys.v19800, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove35), (EN.Certificate.SharedKeys.v20991, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove67), (EN.Certificate.SharedKeys.v21066, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove37), (EN.Certificate.SharedKeys.v26712, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove68), (EN.Certificate.SharedKeys.v27190, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove39), (EN.Certificate.SharedKeys.v31085, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove69), (EN.Certificate.SharedKeys.v31239, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove41), (EN.Certificate.SharedKeys.v26717, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove70), (EN.Certificate.SharedKeys.v27195, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove43), (EN.Certificate.SharedKeys.v31092, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove71), (EN.Certificate.SharedKeys.v31243, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove45), (EN.Certificate.SharedKeys.v35665, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove72), (EN.Certificate.SharedKeys.v36962, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove47), (EN.Certificate.SharedKeys.v38061, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove73), (EN.Certificate.SharedKeys.v38104, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v34999, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove74), (EN.Certificate.SharedKeys.v35339, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove51), (EN.Certificate.SharedKeys.v35956, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove75), (EN.Certificate.SharedKeys.v36090, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove53), (EN.Certificate.SharedKeys.v39342, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove76), (EN.Certificate.SharedKeys.v39433, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove55), (EN.Certificate.SharedKeys.v40092, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove77), (EN.Certificate.SharedKeys.v40197, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v39344, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove78), (EN.Certificate.SharedKeys.v39435, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove59), (EN.Certificate.SharedKeys.v40094, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove79), (EN.Certificate.SharedKeys.v40199, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40582, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove80), (EN.Certificate.SharedKeys.v40623, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40756, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40832, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09345 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1047657) 33554432, #[(⟨6, 1789, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09349, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v19342, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove82), (EN.Certificate.SharedKeys.v19835, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove36), (EN.Certificate.SharedKeys.v20991, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove67), (EN.Certificate.SharedKeys.v21066, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove37), (EN.Certificate.SharedKeys.v26877, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove83), (EN.Certificate.SharedKeys.v27223, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove116), (EN.Certificate.SharedKeys.v31085, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove69), (EN.Certificate.SharedKeys.v31239, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove41), (EN.Certificate.SharedKeys.v26890, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove84), (EN.Certificate.SharedKeys.v27230, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove117), (EN.Certificate.SharedKeys.v31092, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove71), (EN.Certificate.SharedKeys.v31243, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove45), (EN.Certificate.SharedKeys.v36888, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove85), (EN.Certificate.SharedKeys.v36976, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove105), (EN.Certificate.SharedKeys.v38061, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove73), (EN.Certificate.SharedKeys.v38104, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v35208, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove86), (EN.Certificate.SharedKeys.v35385, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove52), (EN.Certificate.SharedKeys.v35956, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove75), (EN.Certificate.SharedKeys.v36090, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove53), (EN.Certificate.SharedKeys.v39504, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove87), (EN.Certificate.SharedKeys.v39595, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove56), (EN.Certificate.SharedKeys.v40092, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove77), (EN.Certificate.SharedKeys.v40197, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v39508, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove88), (EN.Certificate.SharedKeys.v39599, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove60), (EN.Certificate.SharedKeys.v40094, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove79), (EN.Certificate.SharedKeys.v40199, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40652, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove107), (EN.Certificate.SharedKeys.v40689, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove106), (EN.Certificate.SharedKeys.v40756, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40832, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09345 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1121703) 67108864, #[(⟨6, 1789, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39659, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09348, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v22562, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove90), (EN.Certificate.SharedKeys.v23061, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove38), (EN.Certificate.SharedKeys.v26712, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove68), (EN.Certificate.SharedKeys.v27190, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove39), (EN.Certificate.SharedKeys.v26877, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove83), (EN.Certificate.SharedKeys.v27223, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove116), (EN.Certificate.SharedKeys.v31085, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove69), (EN.Certificate.SharedKeys.v31239, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove41), (EN.Certificate.SharedKeys.v28939, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove91), (EN.Certificate.SharedKeys.v30622, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove46), (EN.Certificate.SharedKeys.v35665, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove72), (EN.Certificate.SharedKeys.v36962, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove47), (EN.Certificate.SharedKeys.v36888, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove85), (EN.Certificate.SharedKeys.v36976, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove105), (EN.Certificate.SharedKeys.v38061, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove73), (EN.Certificate.SharedKeys.v38104, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v38511, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove92), (EN.Certificate.SharedKeys.v38607, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove54), (EN.Certificate.SharedKeys.v39342, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove76), (EN.Certificate.SharedKeys.v39433, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove55), (EN.Certificate.SharedKeys.v39504, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove87), (EN.Certificate.SharedKeys.v39595, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove56), (EN.Certificate.SharedKeys.v40092, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove77), (EN.Certificate.SharedKeys.v40197, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v40409, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove93), (EN.Certificate.SharedKeys.v40464, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove62), (EN.Certificate.SharedKeys.v40582, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove80), (EN.Certificate.SharedKeys.v40623, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40652, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove107), (EN.Certificate.SharedKeys.v40689, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove106), (EN.Certificate.SharedKeys.v40756, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40832, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09345 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-202089) 16777216, #[(⟨6, 1789, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39659, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09347, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v22577, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove94), (EN.Certificate.SharedKeys.v23075, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove42), (EN.Certificate.SharedKeys.v26717, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove70), (EN.Certificate.SharedKeys.v27195, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove43), (EN.Certificate.SharedKeys.v26890, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove84), (EN.Certificate.SharedKeys.v27230, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove117), (EN.Certificate.SharedKeys.v31092, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove71), (EN.Certificate.SharedKeys.v31243, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove45), (EN.Certificate.SharedKeys.v28939, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove91), (EN.Certificate.SharedKeys.v30622, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove46), (EN.Certificate.SharedKeys.v35665, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove72), (EN.Certificate.SharedKeys.v36962, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove47), (EN.Certificate.SharedKeys.v36888, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove85), (EN.Certificate.SharedKeys.v36976, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove105), (EN.Certificate.SharedKeys.v38061, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove73), (EN.Certificate.SharedKeys.v38104, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v38531, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove95), (EN.Certificate.SharedKeys.v38609, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove58), (EN.Certificate.SharedKeys.v39344, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove78), (EN.Certificate.SharedKeys.v39435, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove59), (EN.Certificate.SharedKeys.v39508, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove88), (EN.Certificate.SharedKeys.v39599, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove60), (EN.Certificate.SharedKeys.v40094, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove79), (EN.Certificate.SharedKeys.v40199, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40409, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove93), (EN.Certificate.SharedKeys.v40464, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove62), (EN.Certificate.SharedKeys.v40582, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove80), (EN.Certificate.SharedKeys.v40623, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40652, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove107), (EN.Certificate.SharedKeys.v40689, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove106), (EN.Certificate.SharedKeys.v40756, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40832, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09345 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1099941) 33554432, #[(⟨6, 1789, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58997, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09346, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v34746, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove96), (EN.Certificate.SharedKeys.v34830, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove50), (EN.Certificate.SharedKeys.v34999, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove74), (EN.Certificate.SharedKeys.v35339, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove51), (EN.Certificate.SharedKeys.v35208, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove86), (EN.Certificate.SharedKeys.v35385, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove52), (EN.Certificate.SharedKeys.v35956, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove75), (EN.Certificate.SharedKeys.v36090, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove53), (EN.Certificate.SharedKeys.v38511, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove92), (EN.Certificate.SharedKeys.v38607, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove54), (EN.Certificate.SharedKeys.v39342, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove76), (EN.Certificate.SharedKeys.v39433, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove55), (EN.Certificate.SharedKeys.v39504, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove87), (EN.Certificate.SharedKeys.v39595, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove56), (EN.Certificate.SharedKeys.v40092, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove77), (EN.Certificate.SharedKeys.v40197, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v38531, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove95), (EN.Certificate.SharedKeys.v38609, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove58), (EN.Certificate.SharedKeys.v39344, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove78), (EN.Certificate.SharedKeys.v39435, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove59), (EN.Certificate.SharedKeys.v39508, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove88), (EN.Certificate.SharedKeys.v39599, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove60), (EN.Certificate.SharedKeys.v40094, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove79), (EN.Certificate.SharedKeys.v40199, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40409, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove93), (EN.Certificate.SharedKeys.v40464, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove62), (EN.Certificate.SharedKeys.v40582, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove80), (EN.Certificate.SharedKeys.v40623, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40652, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove107), (EN.Certificate.SharedKeys.v40689, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove106), (EN.Certificate.SharedKeys.v40756, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40832, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03620 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-576111) 67108864, #[(⟨5, 495, 5, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 495, 5, 6, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 1789, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 7, 12, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 10, 11, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03622, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove0), (EN.Certificate.SharedKeys.v09357, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove32), (EN.Certificate.SharedKeys.v11479, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove19), (EN.Certificate.SharedKeys.v11536, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove31), (EN.Certificate.SharedKeys.v11891, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove97), (EN.Certificate.SharedKeys.v13767, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove27), (EN.Certificate.SharedKeys.v15099, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove23), (EN.Certificate.SharedKeys.v15143, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove129), (EN.Certificate.SharedKeys.v15649, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove24), (EN.Certificate.SharedKeys.v13767, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove130), (EN.Certificate.SharedKeys.v15099, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove131), (EN.Certificate.SharedKeys.v15143, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove128), (EN.Certificate.SharedKeys.v15649, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove99), (EN.Certificate.SharedKeys.v15213, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove100), (EN.Certificate.SharedKeys.v15685, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove101), (EN.Certificate.SharedKeys.v15805, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove102), (EN.Certificate.SharedKeys.v15881, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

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
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03620 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2059289) 67108864, #[(⟨5, 495, 5, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 495, 5, 6, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 1759, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7103, 7, 12, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7103, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8159, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 4063, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 11, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03629, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove0), (EN.Certificate.SharedKeys.v08531, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove17), (EN.Certificate.SharedKeys.v11431, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove18), (EN.Certificate.SharedKeys.v11479, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove19), (EN.Certificate.SharedKeys.v11891, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove97), (EN.Certificate.SharedKeys.v11443, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove21), (EN.Certificate.SharedKeys.v15053, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove22), (EN.Certificate.SharedKeys.v15099, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove23), (EN.Certificate.SharedKeys.v15649, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove24), (EN.Certificate.SharedKeys.v11443, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove2), (EN.Certificate.SharedKeys.v15053, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove4), (EN.Certificate.SharedKeys.v15099, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove131), (EN.Certificate.SharedKeys.v15649, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove99), (EN.Certificate.SharedKeys.v11895, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove103), (EN.Certificate.SharedKeys.v15653, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove12), (EN.Certificate.SharedKeys.v15685, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove101), (EN.Certificate.SharedKeys.v15881, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03620 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1158795) 67108864, #[(⟨5, 495, 5, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 495, 5, 6, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 1789, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7166, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8159, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 11, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03625, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove0), (EN.Certificate.SharedKeys.v09227, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove30), (EN.Certificate.SharedKeys.v11431, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove18), (EN.Certificate.SharedKeys.v11536, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove31), (EN.Certificate.SharedKeys.v11891, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove97), (EN.Certificate.SharedKeys.v13638, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove26), (EN.Certificate.SharedKeys.v15053, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove22), (EN.Certificate.SharedKeys.v15143, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove129), (EN.Certificate.SharedKeys.v15649, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove24), (EN.Certificate.SharedKeys.v13638, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove3), (EN.Certificate.SharedKeys.v15053, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove4), (EN.Certificate.SharedKeys.v15143, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove128), (EN.Certificate.SharedKeys.v15649, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove99), (EN.Certificate.SharedKeys.v15154, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove104), (EN.Certificate.SharedKeys.v15653, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove12), (EN.Certificate.SharedKeys.v15805, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove102), (EN.Certificate.SharedKeys.v15881, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11392
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11408

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03620 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-122565) 16777216, #[(⟨5, 495, 5, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 495, 5, 6, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 11, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03621, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove132), (EN.Certificate.SharedKeys.v09260, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove25), (EN.Certificate.SharedKeys.v11443, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove21), (EN.Certificate.SharedKeys.v13638, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove26), (EN.Certificate.SharedKeys.v15053, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove22), (EN.Certificate.SharedKeys.v13767, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove27), (EN.Certificate.SharedKeys.v15099, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove23), (EN.Certificate.SharedKeys.v15143, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove129), (EN.Certificate.SharedKeys.v15649, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove24), (EN.Certificate.SharedKeys.v11547, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove9), (EN.Certificate.SharedKeys.v11895, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove103), (EN.Certificate.SharedKeys.v15154, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove104), (EN.Certificate.SharedKeys.v15653, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove12), (EN.Certificate.SharedKeys.v15213, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove100), (EN.Certificate.SharedKeys.v15685, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove101), (EN.Certificate.SharedKeys.v15805, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove102), (EN.Certificate.SharedKeys.v15881, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-122565) 16777216, #[(⟨5, 495, 5, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 495, 5, 6, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 11, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09352 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2698877) 67108864, #[(⟨6, 1789, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44027, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114043, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114045, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09357, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v17894, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove34), (EN.Certificate.SharedKeys.v19801, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove35), (EN.Certificate.SharedKeys.v19836, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove36), (EN.Certificate.SharedKeys.v21067, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove37), (EN.Certificate.SharedKeys.v23065, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove38), (EN.Certificate.SharedKeys.v27192, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove39), (EN.Certificate.SharedKeys.v27225, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove116), (EN.Certificate.SharedKeys.v31241, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove41), (EN.Certificate.SharedKeys.v23065, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove42), (EN.Certificate.SharedKeys.v27192, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove43), (EN.Certificate.SharedKeys.v27225, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove117), (EN.Certificate.SharedKeys.v31241, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove45), (EN.Certificate.SharedKeys.v30624, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove46), (EN.Certificate.SharedKeys.v36963, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove47), (EN.Certificate.SharedKeys.v36977, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove105), (EN.Certificate.SharedKeys.v38105, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v34831, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove50), (EN.Certificate.SharedKeys.v35340, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove51), (EN.Certificate.SharedKeys.v35386, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove52), (EN.Certificate.SharedKeys.v36091, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove53), (EN.Certificate.SharedKeys.v38608, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove54), (EN.Certificate.SharedKeys.v39434, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove55), (EN.Certificate.SharedKeys.v39596, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove56), (EN.Certificate.SharedKeys.v40198, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v38608, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove58), (EN.Certificate.SharedKeys.v39434, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove59), (EN.Certificate.SharedKeys.v39596, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove60), (EN.Certificate.SharedKeys.v40198, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40465, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove62), (EN.Certificate.SharedKeys.v40624, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40690, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove106), (EN.Certificate.SharedKeys.v40833, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09352 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3582691) 67108864, #[(⟨6, 1789, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44027, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61111, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114043, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114170, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114554, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09356, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v18919, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove66), (EN.Certificate.SharedKeys.v19801, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove35), (EN.Certificate.SharedKeys.v20992, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove67), (EN.Certificate.SharedKeys.v21067, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove37), (EN.Certificate.SharedKeys.v26714, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove68), (EN.Certificate.SharedKeys.v27192, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove39), (EN.Certificate.SharedKeys.v31087, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove69), (EN.Certificate.SharedKeys.v31241, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove41), (EN.Certificate.SharedKeys.v26714, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove70), (EN.Certificate.SharedKeys.v27192, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove43), (EN.Certificate.SharedKeys.v31087, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove71), (EN.Certificate.SharedKeys.v31241, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove45), (EN.Certificate.SharedKeys.v35667, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove72), (EN.Certificate.SharedKeys.v36963, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove47), (EN.Certificate.SharedKeys.v38062, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove73), (EN.Certificate.SharedKeys.v38105, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v35000, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove74), (EN.Certificate.SharedKeys.v35340, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove51), (EN.Certificate.SharedKeys.v35957, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove75), (EN.Certificate.SharedKeys.v36091, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove53), (EN.Certificate.SharedKeys.v39343, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove76), (EN.Certificate.SharedKeys.v39434, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove55), (EN.Certificate.SharedKeys.v40093, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove77), (EN.Certificate.SharedKeys.v40198, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v39343, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove78), (EN.Certificate.SharedKeys.v39434, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove59), (EN.Certificate.SharedKeys.v40093, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove79), (EN.Certificate.SharedKeys.v40198, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40583, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove80), (EN.Certificate.SharedKeys.v40624, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40757, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40833, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09352 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3132489) 67108864, #[(⟨6, 1789, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111598, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114045, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114170, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114556, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09355, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v19343, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove82), (EN.Certificate.SharedKeys.v19836, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove36), (EN.Certificate.SharedKeys.v20992, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove67), (EN.Certificate.SharedKeys.v21067, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove37), (EN.Certificate.SharedKeys.v26879, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove83), (EN.Certificate.SharedKeys.v27225, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove116), (EN.Certificate.SharedKeys.v31087, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove69), (EN.Certificate.SharedKeys.v31241, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove41), (EN.Certificate.SharedKeys.v26879, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove84), (EN.Certificate.SharedKeys.v27225, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove117), (EN.Certificate.SharedKeys.v31087, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove71), (EN.Certificate.SharedKeys.v31241, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove45), (EN.Certificate.SharedKeys.v36889, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove85), (EN.Certificate.SharedKeys.v36977, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove105), (EN.Certificate.SharedKeys.v38062, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove73), (EN.Certificate.SharedKeys.v38105, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v35209, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove86), (EN.Certificate.SharedKeys.v35386, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove52), (EN.Certificate.SharedKeys.v35957, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove75), (EN.Certificate.SharedKeys.v36091, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove53), (EN.Certificate.SharedKeys.v39505, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove87), (EN.Certificate.SharedKeys.v39596, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove56), (EN.Certificate.SharedKeys.v40093, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove77), (EN.Certificate.SharedKeys.v40198, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v39505, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove88), (EN.Certificate.SharedKeys.v39596, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove60), (EN.Certificate.SharedKeys.v40093, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove79), (EN.Certificate.SharedKeys.v40198, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40653, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove107), (EN.Certificate.SharedKeys.v40690, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove106), (EN.Certificate.SharedKeys.v40757, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40833, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09352 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-256429) 33554432, #[(⟨6, 1789, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39659, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09354, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove115), (EN.Certificate.SharedKeys.v22568, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove90), (EN.Certificate.SharedKeys.v23065, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove38), (EN.Certificate.SharedKeys.v26714, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove68), (EN.Certificate.SharedKeys.v27192, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove39), (EN.Certificate.SharedKeys.v26879, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove83), (EN.Certificate.SharedKeys.v27225, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove116), (EN.Certificate.SharedKeys.v31087, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove69), (EN.Certificate.SharedKeys.v31241, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove41), (EN.Certificate.SharedKeys.v28941, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove91), (EN.Certificate.SharedKeys.v30624, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove46), (EN.Certificate.SharedKeys.v35667, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove72), (EN.Certificate.SharedKeys.v36963, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove47), (EN.Certificate.SharedKeys.v36889, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove85), (EN.Certificate.SharedKeys.v36977, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove105), (EN.Certificate.SharedKeys.v38062, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove73), (EN.Certificate.SharedKeys.v38105, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v38518, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove92), (EN.Certificate.SharedKeys.v38608, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove54), (EN.Certificate.SharedKeys.v39343, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove76), (EN.Certificate.SharedKeys.v39434, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove55), (EN.Certificate.SharedKeys.v39505, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove87), (EN.Certificate.SharedKeys.v39596, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove56), (EN.Certificate.SharedKeys.v40093, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove77), (EN.Certificate.SharedKeys.v40198, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v40410, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove93), (EN.Certificate.SharedKeys.v40465, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove62), (EN.Certificate.SharedKeys.v40583, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove80), (EN.Certificate.SharedKeys.v40624, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40653, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove107), (EN.Certificate.SharedKeys.v40690, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove106), (EN.Certificate.SharedKeys.v40757, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40833, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-256429) 33554432, #[(⟨6, 1789, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39659, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09352 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3332481) 67108864, #[(⟨6, 1789, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58997, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113979, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114042, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114043, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114044, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114045, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114170, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114490, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09353, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v34747, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove96), (EN.Certificate.SharedKeys.v34831, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove50), (EN.Certificate.SharedKeys.v35000, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove74), (EN.Certificate.SharedKeys.v35340, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove51), (EN.Certificate.SharedKeys.v35209, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove86), (EN.Certificate.SharedKeys.v35386, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove52), (EN.Certificate.SharedKeys.v35957, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove75), (EN.Certificate.SharedKeys.v36091, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove53), (EN.Certificate.SharedKeys.v38518, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove92), (EN.Certificate.SharedKeys.v38608, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove54), (EN.Certificate.SharedKeys.v39343, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove76), (EN.Certificate.SharedKeys.v39434, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove55), (EN.Certificate.SharedKeys.v39505, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove87), (EN.Certificate.SharedKeys.v39596, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove56), (EN.Certificate.SharedKeys.v40093, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove77), (EN.Certificate.SharedKeys.v40198, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v38518, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove95), (EN.Certificate.SharedKeys.v38608, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove58), (EN.Certificate.SharedKeys.v39343, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove78), (EN.Certificate.SharedKeys.v39434, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove59), (EN.Certificate.SharedKeys.v39505, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove88), (EN.Certificate.SharedKeys.v39596, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove60), (EN.Certificate.SharedKeys.v40093, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove79), (EN.Certificate.SharedKeys.v40198, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40410, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove93), (EN.Certificate.SharedKeys.v40465, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove62), (EN.Certificate.SharedKeys.v40583, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove80), (EN.Certificate.SharedKeys.v40624, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40653, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove107), (EN.Certificate.SharedKeys.v40690, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove106), (EN.Certificate.SharedKeys.v40757, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40833, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03648 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1100649) 67108864, #[(⟨5, 511, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03651, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove133), (EN.Certificate.SharedKeys.v09363, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove134), (EN.Certificate.SharedKeys.v11610, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove135), (EN.Certificate.SharedKeys.v11641, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove136), (EN.Certificate.SharedKeys.v11907, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove137), (EN.Certificate.SharedKeys.v14108, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove138), (EN.Certificate.SharedKeys.v15263, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove139), (EN.Certificate.SharedKeys.v15294, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove140), (EN.Certificate.SharedKeys.v15703, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove141), (EN.Certificate.SharedKeys.v14108, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove142), (EN.Certificate.SharedKeys.v15263, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove143), (EN.Certificate.SharedKeys.v15294, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove144), (EN.Certificate.SharedKeys.v15703, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove145), (EN.Certificate.SharedKeys.v15570, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove146), (EN.Certificate.SharedKeys.v15821, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove147), (EN.Certificate.SharedKeys.v15837, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove148), (EN.Certificate.SharedKeys.v15890, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03648 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-371367) 33554432, #[(⟨5, 511, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15871, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03652, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove133), (EN.Certificate.SharedKeys.v09362, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v11610, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove135), (EN.Certificate.SharedKeys.v11639, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove151), (EN.Certificate.SharedKeys.v11907, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove137), (EN.Certificate.SharedKeys.v14106, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove152), (EN.Certificate.SharedKeys.v15263, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove139), (EN.Certificate.SharedKeys.v15292, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove153), (EN.Certificate.SharedKeys.v15703, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove141), (EN.Certificate.SharedKeys.v14106, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove154), (EN.Certificate.SharedKeys.v15263, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove143), (EN.Certificate.SharedKeys.v15292, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove155), (EN.Certificate.SharedKeys.v15703, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove145), (EN.Certificate.SharedKeys.v15568, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove156), (EN.Certificate.SharedKeys.v15821, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove147), (EN.Certificate.SharedKeys.v15835, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove157), (EN.Certificate.SharedKeys.v15890, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03648 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-372767) 33554432, #[(⟨5, 511, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 1791, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7167, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03650, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove133), (EN.Certificate.SharedKeys.v09459, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove158), (EN.Certificate.SharedKeys.v11639, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove151), (EN.Certificate.SharedKeys.v11641, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove136), (EN.Certificate.SharedKeys.v11907, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove137), (EN.Certificate.SharedKeys.v14304, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove159), (EN.Certificate.SharedKeys.v15292, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove153), (EN.Certificate.SharedKeys.v15294, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove140), (EN.Certificate.SharedKeys.v15703, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove141), (EN.Certificate.SharedKeys.v14304, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove160), (EN.Certificate.SharedKeys.v15292, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove155), (EN.Certificate.SharedKeys.v15294, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove144), (EN.Certificate.SharedKeys.v15703, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove145), (EN.Certificate.SharedKeys.v15696, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove161), (EN.Certificate.SharedKeys.v15835, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove157), (EN.Certificate.SharedKeys.v15837, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove148), (EN.Certificate.SharedKeys.v15890, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03648 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-246519) 33554432, #[(⟨5, 511, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 5879, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15871, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03649, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove162), (EN.Certificate.SharedKeys.v12202, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove163), (EN.Certificate.SharedKeys.v14106, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove152), (EN.Certificate.SharedKeys.v14108, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove138), (EN.Certificate.SharedKeys.v15263, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove139), (EN.Certificate.SharedKeys.v14304, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove159), (EN.Certificate.SharedKeys.v15292, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove153), (EN.Certificate.SharedKeys.v15294, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove140), (EN.Certificate.SharedKeys.v15703, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove141), (EN.Certificate.SharedKeys.v14392, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove164), (EN.Certificate.SharedKeys.v15568, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove156), (EN.Certificate.SharedKeys.v15570, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove146), (EN.Certificate.SharedKeys.v15821, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove147), (EN.Certificate.SharedKeys.v15696, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove161), (EN.Certificate.SharedKeys.v15835, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove157), (EN.Certificate.SharedKeys.v15837, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove148), (EN.Certificate.SharedKeys.v15890, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-246519) 33554432, #[(⟨5, 511, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 5879, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15871, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09358 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1118283) 67108864, #[(⟨6, 1791, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114495, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09363, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v17895, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove165), (EN.Certificate.SharedKeys.v19844, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove166), (EN.Certificate.SharedKeys.v19853, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove167), (EN.Certificate.SharedKeys.v21068, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove168), (EN.Certificate.SharedKeys.v23127, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove169), (EN.Certificate.SharedKeys.v27239, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove170), (EN.Certificate.SharedKeys.v27247, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove171), (EN.Certificate.SharedKeys.v31246, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (EN.Certificate.SharedKeys.v23127, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove173), (EN.Certificate.SharedKeys.v27239, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove174), (EN.Certificate.SharedKeys.v27247, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove175), (EN.Certificate.SharedKeys.v31246, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove176), (EN.Certificate.SharedKeys.v30720, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove177), (EN.Certificate.SharedKeys.v36984, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove178), (EN.Certificate.SharedKeys.v36989, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove179), (EN.Certificate.SharedKeys.v38106, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v34834, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove181), (EN.Certificate.SharedKeys.v35394, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove182), (EN.Certificate.SharedKeys.v35404, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove183), (EN.Certificate.SharedKeys.v36094, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (EN.Certificate.SharedKeys.v38671, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove185), (EN.Certificate.SharedKeys.v39710, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v39723, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (EN.Certificate.SharedKeys.v40276, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v38671, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove189), (EN.Certificate.SharedKeys.v39710, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (EN.Certificate.SharedKeys.v39723, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove191), (EN.Certificate.SharedKeys.v40276, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40512, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove193), (EN.Certificate.SharedKeys.v40769, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40779, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40870, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09358 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-133723) 16777216, #[(⟨6, 1791, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114558, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09362, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v19355, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove197), (EN.Certificate.SharedKeys.v19844, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove166), (EN.Certificate.SharedKeys.v20995, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove198), (EN.Certificate.SharedKeys.v21068, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove168), (EN.Certificate.SharedKeys.v26905, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove199), (EN.Certificate.SharedKeys.v27239, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove170), (EN.Certificate.SharedKeys.v31095, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove200), (EN.Certificate.SharedKeys.v31246, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (EN.Certificate.SharedKeys.v26905, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove201), (EN.Certificate.SharedKeys.v27239, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove174), (EN.Certificate.SharedKeys.v31095, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove202), (EN.Certificate.SharedKeys.v31246, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove176), (EN.Certificate.SharedKeys.v36909, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove203), (EN.Certificate.SharedKeys.v36984, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove178), (EN.Certificate.SharedKeys.v38065, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove204), (EN.Certificate.SharedKeys.v38106, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v35219, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove205), (EN.Certificate.SharedKeys.v35394, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove182), (EN.Certificate.SharedKeys.v35960, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove206), (EN.Certificate.SharedKeys.v36094, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (EN.Certificate.SharedKeys.v39605, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove207), (EN.Certificate.SharedKeys.v39710, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v40200, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (EN.Certificate.SharedKeys.v40276, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v39605, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove209), (EN.Certificate.SharedKeys.v39710, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (EN.Certificate.SharedKeys.v40200, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove210), (EN.Certificate.SharedKeys.v40276, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40693, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove211), (EN.Certificate.SharedKeys.v40769, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40834, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40870, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09358 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-471783) 33554432, #[(⟨6, 1791, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7151, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114558, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09361, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v19360, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove213), (EN.Certificate.SharedKeys.v19853, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove167), (EN.Certificate.SharedKeys.v20995, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove198), (EN.Certificate.SharedKeys.v21068, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove168), (EN.Certificate.SharedKeys.v26928, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove214), (EN.Certificate.SharedKeys.v27247, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove171), (EN.Certificate.SharedKeys.v31095, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove200), (EN.Certificate.SharedKeys.v31246, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (EN.Certificate.SharedKeys.v26928, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove215), (EN.Certificate.SharedKeys.v27247, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove175), (EN.Certificate.SharedKeys.v31095, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove202), (EN.Certificate.SharedKeys.v31246, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove176), (EN.Certificate.SharedKeys.v36930, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove216), (EN.Certificate.SharedKeys.v36989, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove179), (EN.Certificate.SharedKeys.v38065, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove204), (EN.Certificate.SharedKeys.v38106, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v35225, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove217), (EN.Certificate.SharedKeys.v35404, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove183), (EN.Certificate.SharedKeys.v35960, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove206), (EN.Certificate.SharedKeys.v36094, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (EN.Certificate.SharedKeys.v39618, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove218), (EN.Certificate.SharedKeys.v39723, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (EN.Certificate.SharedKeys.v40200, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (EN.Certificate.SharedKeys.v40276, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v39618, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove219), (EN.Certificate.SharedKeys.v39723, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove191), (EN.Certificate.SharedKeys.v40200, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove210), (EN.Certificate.SharedKeys.v40276, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40703, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove220), (EN.Certificate.SharedKeys.v40779, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40834, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40870, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11408
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11424

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09358 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-481335) 33554432, #[(⟨6, 1791, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39663, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09360, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove221), (EN.Certificate.SharedKeys.v22620, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove222), (EN.Certificate.SharedKeys.v23127, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove169), (EN.Certificate.SharedKeys.v26905, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove199), (EN.Certificate.SharedKeys.v27239, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove170), (EN.Certificate.SharedKeys.v26928, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove214), (EN.Certificate.SharedKeys.v27247, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove171), (EN.Certificate.SharedKeys.v31095, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove200), (EN.Certificate.SharedKeys.v31246, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (EN.Certificate.SharedKeys.v30375, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove223), (EN.Certificate.SharedKeys.v30720, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove177), (EN.Certificate.SharedKeys.v36909, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove203), (EN.Certificate.SharedKeys.v36984, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove178), (EN.Certificate.SharedKeys.v36930, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove216), (EN.Certificate.SharedKeys.v36989, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove179), (EN.Certificate.SharedKeys.v38065, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove204), (EN.Certificate.SharedKeys.v38106, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v38610, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove224), (EN.Certificate.SharedKeys.v38671, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove185), (EN.Certificate.SharedKeys.v39605, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove207), (EN.Certificate.SharedKeys.v39710, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v39618, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove218), (EN.Certificate.SharedKeys.v39723, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (EN.Certificate.SharedKeys.v40200, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (EN.Certificate.SharedKeys.v40276, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v40466, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove225), (EN.Certificate.SharedKeys.v40512, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove193), (EN.Certificate.SharedKeys.v40693, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove211), (EN.Certificate.SharedKeys.v40769, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40703, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove220), (EN.Certificate.SharedKeys.v40779, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40834, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40870, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-481335) 33554432, #[(⟨6, 1791, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39663, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09358 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2604357) 67108864, #[(⟨6, 1791, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58999, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113983, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114046, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114046, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09359, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v34750, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove226), (EN.Certificate.SharedKeys.v34834, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove181), (EN.Certificate.SharedKeys.v35219, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove205), (EN.Certificate.SharedKeys.v35394, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove182), (EN.Certificate.SharedKeys.v35225, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove217), (EN.Certificate.SharedKeys.v35404, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove183), (EN.Certificate.SharedKeys.v35960, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove206), (EN.Certificate.SharedKeys.v36094, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (EN.Certificate.SharedKeys.v38610, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove224), (EN.Certificate.SharedKeys.v38671, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove185), (EN.Certificate.SharedKeys.v39605, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove207), (EN.Certificate.SharedKeys.v39710, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v39618, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove218), (EN.Certificate.SharedKeys.v39723, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (EN.Certificate.SharedKeys.v40200, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (EN.Certificate.SharedKeys.v40276, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v38610, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove227), (EN.Certificate.SharedKeys.v38671, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove189), (EN.Certificate.SharedKeys.v39605, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove209), (EN.Certificate.SharedKeys.v39710, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (EN.Certificate.SharedKeys.v39618, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove219), (EN.Certificate.SharedKeys.v39723, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove191), (EN.Certificate.SharedKeys.v40200, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove210), (EN.Certificate.SharedKeys.v40276, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40466, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove225), (EN.Certificate.SharedKeys.v40512, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove193), (EN.Certificate.SharedKeys.v40693, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove211), (EN.Certificate.SharedKeys.v40769, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40703, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove220), (EN.Certificate.SharedKeys.v40779, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40834, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40870, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03661 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1171737) 67108864, #[(⟨5, 511, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4095, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 8191, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03664, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove133), (EN.Certificate.SharedKeys.v09368, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v11616, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove135), (EN.Certificate.SharedKeys.v11616, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove151), (EN.Certificate.SharedKeys.v11911, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove137), (EN.Certificate.SharedKeys.v14114, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove152), (EN.Certificate.SharedKeys.v15270, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove139), (EN.Certificate.SharedKeys.v15270, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove153), (EN.Certificate.SharedKeys.v15708, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove141), (EN.Certificate.SharedKeys.v14114, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove154), (EN.Certificate.SharedKeys.v15270, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove143), (EN.Certificate.SharedKeys.v15270, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove155), (EN.Certificate.SharedKeys.v15708, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove145), (EN.Certificate.SharedKeys.v15575, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove156), (EN.Certificate.SharedKeys.v15827, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove228), (EN.Certificate.SharedKeys.v15827, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove157), (EN.Certificate.SharedKeys.v15895, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03661 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-191743) 33554432, #[(⟨5, 511, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15871, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03663, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove229), (EN.Certificate.SharedKeys.v09386, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove134), (EN.Certificate.SharedKeys.v11616, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove135), (EN.Certificate.SharedKeys.v11658, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove136), (EN.Certificate.SharedKeys.v11911, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove137), (EN.Certificate.SharedKeys.v14154, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove138), (EN.Certificate.SharedKeys.v15270, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove139), (EN.Certificate.SharedKeys.v15318, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove140), (EN.Certificate.SharedKeys.v15708, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove141), (EN.Certificate.SharedKeys.v14154, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove142), (EN.Certificate.SharedKeys.v15270, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove143), (EN.Certificate.SharedKeys.v15318, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove144), (EN.Certificate.SharedKeys.v15708, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove145), (EN.Certificate.SharedKeys.v15606, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove146), (EN.Certificate.SharedKeys.v15827, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove228), (EN.Certificate.SharedKeys.v15851, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove148), (EN.Certificate.SharedKeys.v15895, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-191743) 33554432, #[(⟨5, 511, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15871, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03661 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-496669) 67108864, #[(⟨5, 511, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 15871, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03662, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove162), (EN.Certificate.SharedKeys.v12208, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove163), (EN.Certificate.SharedKeys.v14114, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove152), (EN.Certificate.SharedKeys.v14154, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove138), (EN.Certificate.SharedKeys.v15270, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove139), (EN.Certificate.SharedKeys.v14154, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove159), (EN.Certificate.SharedKeys.v15270, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove153), (EN.Certificate.SharedKeys.v15318, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove140), (EN.Certificate.SharedKeys.v15708, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove141), (EN.Certificate.SharedKeys.v14397, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove164), (EN.Certificate.SharedKeys.v15575, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove156), (EN.Certificate.SharedKeys.v15606, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove146), (EN.Certificate.SharedKeys.v15827, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove228), (EN.Certificate.SharedKeys.v15606, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove161), (EN.Certificate.SharedKeys.v15827, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove157), (EN.Certificate.SharedKeys.v15851, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove148), (EN.Certificate.SharedKeys.v15895, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-496669) 67108864, #[(⟨5, 511, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 15871, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09364 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-914951) 33554432, #[(⟨6, 1791, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15359, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48127, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61183, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 114175, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114495, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114687, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09368, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v17896, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove165), (EN.Certificate.SharedKeys.v19845, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove166), (EN.Certificate.SharedKeys.v19845, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove167), (EN.Certificate.SharedKeys.v21069, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove168), (EN.Certificate.SharedKeys.v23128, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove169), (EN.Certificate.SharedKeys.v27240, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove170), (EN.Certificate.SharedKeys.v27240, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove171), (EN.Certificate.SharedKeys.v31247, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (EN.Certificate.SharedKeys.v23128, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove173), (EN.Certificate.SharedKeys.v27240, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove174), (EN.Certificate.SharedKeys.v27240, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove175), (EN.Certificate.SharedKeys.v31247, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove176), (EN.Certificate.SharedKeys.v30721, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove177), (EN.Certificate.SharedKeys.v36985, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove230), (EN.Certificate.SharedKeys.v36985, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove179), (EN.Certificate.SharedKeys.v38107, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v34835, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove181), (EN.Certificate.SharedKeys.v35395, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove182), (EN.Certificate.SharedKeys.v35395, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove183), (EN.Certificate.SharedKeys.v36095, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (EN.Certificate.SharedKeys.v38672, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove185), (EN.Certificate.SharedKeys.v39711, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v39711, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (EN.Certificate.SharedKeys.v40277, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v38672, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove189), (EN.Certificate.SharedKeys.v39711, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (EN.Certificate.SharedKeys.v39711, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove191), (EN.Certificate.SharedKeys.v40277, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40513, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove193), (EN.Certificate.SharedKeys.v40770, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40770, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40871, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09364 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (58753) 16777216, #[(⟨6, 1791, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114558, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09367, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove231), (EN.Certificate.SharedKeys.v19356, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove197), (EN.Certificate.SharedKeys.v19845, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove166), (EN.Certificate.SharedKeys.v20996, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove198), (EN.Certificate.SharedKeys.v21069, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove168), (EN.Certificate.SharedKeys.v26907, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove199), (EN.Certificate.SharedKeys.v27240, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove170), (EN.Certificate.SharedKeys.v31096, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove200), (EN.Certificate.SharedKeys.v31247, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (EN.Certificate.SharedKeys.v26907, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove201), (EN.Certificate.SharedKeys.v27240, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove174), (EN.Certificate.SharedKeys.v31096, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove202), (EN.Certificate.SharedKeys.v31247, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove176), (EN.Certificate.SharedKeys.v36911, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove203), (EN.Certificate.SharedKeys.v36985, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove230), (EN.Certificate.SharedKeys.v38066, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove204), (EN.Certificate.SharedKeys.v38107, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v35220, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove205), (EN.Certificate.SharedKeys.v35395, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove182), (EN.Certificate.SharedKeys.v35961, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove206), (EN.Certificate.SharedKeys.v36095, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (EN.Certificate.SharedKeys.v39606, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove207), (EN.Certificate.SharedKeys.v39711, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v40201, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (EN.Certificate.SharedKeys.v40277, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v39606, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove209), (EN.Certificate.SharedKeys.v39711, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (EN.Certificate.SharedKeys.v40201, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove210), (EN.Certificate.SharedKeys.v40277, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40694, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove211), (EN.Certificate.SharedKeys.v40770, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40835, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40871, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (58753) 16777216, #[(⟨6, 1791, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114558, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09364 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-268065) 67108864, #[(⟨6, 1791, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39663, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111615, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114559, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09366, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove221), (EN.Certificate.SharedKeys.v22621, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove222), (EN.Certificate.SharedKeys.v23128, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove169), (EN.Certificate.SharedKeys.v26907, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove199), (EN.Certificate.SharedKeys.v27240, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove170), (EN.Certificate.SharedKeys.v26907, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove214), (EN.Certificate.SharedKeys.v27240, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove171), (EN.Certificate.SharedKeys.v31096, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove200), (EN.Certificate.SharedKeys.v31247, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (EN.Certificate.SharedKeys.v30376, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove223), (EN.Certificate.SharedKeys.v30721, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove177), (EN.Certificate.SharedKeys.v36911, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove203), (EN.Certificate.SharedKeys.v36985, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove230), (EN.Certificate.SharedKeys.v36911, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove216), (EN.Certificate.SharedKeys.v36985, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove179), (EN.Certificate.SharedKeys.v38066, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove204), (EN.Certificate.SharedKeys.v38107, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v38611, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove224), (EN.Certificate.SharedKeys.v38672, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove185), (EN.Certificate.SharedKeys.v39606, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove207), (EN.Certificate.SharedKeys.v39711, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v39606, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove218), (EN.Certificate.SharedKeys.v39711, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (EN.Certificate.SharedKeys.v40201, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (EN.Certificate.SharedKeys.v40277, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v40467, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove225), (EN.Certificate.SharedKeys.v40513, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove193), (EN.Certificate.SharedKeys.v40694, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove211), (EN.Certificate.SharedKeys.v40770, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40694, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove220), (EN.Certificate.SharedKeys.v40770, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40835, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40871, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-268065) 67108864, #[(⟨6, 1791, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39663, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111615, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114559, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09364 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-672523) 16777216, #[(⟨6, 1791, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58999, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59135, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61179, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113983, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114046, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 114047, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 114174, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114559, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09365, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v34751, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove226), (EN.Certificate.SharedKeys.v34835, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove181), (EN.Certificate.SharedKeys.v35220, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove205), (EN.Certificate.SharedKeys.v35395, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove182), (EN.Certificate.SharedKeys.v35220, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove217), (EN.Certificate.SharedKeys.v35395, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove183), (EN.Certificate.SharedKeys.v35961, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove206), (EN.Certificate.SharedKeys.v36095, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (EN.Certificate.SharedKeys.v38611, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove224), (EN.Certificate.SharedKeys.v38672, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove185), (EN.Certificate.SharedKeys.v39606, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove207), (EN.Certificate.SharedKeys.v39711, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v39606, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove218), (EN.Certificate.SharedKeys.v39711, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (EN.Certificate.SharedKeys.v40201, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (EN.Certificate.SharedKeys.v40277, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v38611, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove227), (EN.Certificate.SharedKeys.v38672, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove189), (EN.Certificate.SharedKeys.v39606, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove209), (EN.Certificate.SharedKeys.v39711, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (EN.Certificate.SharedKeys.v39606, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove219), (EN.Certificate.SharedKeys.v39711, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove191), (EN.Certificate.SharedKeys.v40201, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove210), (EN.Certificate.SharedKeys.v40277, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40467, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove225), (EN.Certificate.SharedKeys.v40513, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove193), (EN.Certificate.SharedKeys.v40694, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove211), (EN.Certificate.SharedKeys.v40770, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40694, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove220), (EN.Certificate.SharedKeys.v40770, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40835, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40871, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03680 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2181923) 67108864, #[(⟨5, 511, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03685, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove133), (EN.Certificate.SharedKeys.v09375, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v11623, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove135), (EN.Certificate.SharedKeys.v11648, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove151), (EN.Certificate.SharedKeys.v11917, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove137), (EN.Certificate.SharedKeys.v14063, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove152), (EN.Certificate.SharedKeys.v15270, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove232), (EN.Certificate.SharedKeys.v15299, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove153), (EN.Certificate.SharedKeys.v15715, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove141), (EN.Certificate.SharedKeys.v14121, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove154), (EN.Certificate.SharedKeys.v15277, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove233), (EN.Certificate.SharedKeys.v15313, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove155), (EN.Certificate.SharedKeys.v15721, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove145), (EN.Certificate.SharedKeys.v15526, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove156), (EN.Certificate.SharedKeys.v15827, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove147), (EN.Certificate.SharedKeys.v15847, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove234), (EN.Certificate.SharedKeys.v15901, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03680 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-551001) 33554432, #[(⟨5, 511, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15871, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03684, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove133), (EN.Certificate.SharedKeys.v09393, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove134), (EN.Certificate.SharedKeys.v11623, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove135), (EN.Certificate.SharedKeys.v11677, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove136), (EN.Certificate.SharedKeys.v11917, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove137), (EN.Certificate.SharedKeys.v14133, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove138), (EN.Certificate.SharedKeys.v15270, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove232), (EN.Certificate.SharedKeys.v15342, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove140), (EN.Certificate.SharedKeys.v15715, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove141), (EN.Certificate.SharedKeys.v14161, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove142), (EN.Certificate.SharedKeys.v15277, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove233), (EN.Certificate.SharedKeys.v15349, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove144), (EN.Certificate.SharedKeys.v15721, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove145), (EN.Certificate.SharedKeys.v15585, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove146), (EN.Certificate.SharedKeys.v15827, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove147), (EN.Certificate.SharedKeys.v15865, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove148), (EN.Certificate.SharedKeys.v15901, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11424
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11440

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03680 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-167069) 16777216, #[(⟨5, 511, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15871, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03683, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove133), (EN.Certificate.SharedKeys.v09466, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove158), (EN.Certificate.SharedKeys.v11648, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove151), (EN.Certificate.SharedKeys.v11677, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove136), (EN.Certificate.SharedKeys.v11917, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove137), (EN.Certificate.SharedKeys.v14265, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove159), (EN.Certificate.SharedKeys.v15299, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove153), (EN.Certificate.SharedKeys.v15342, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove140), (EN.Certificate.SharedKeys.v15715, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove141), (EN.Certificate.SharedKeys.v14311, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove160), (EN.Certificate.SharedKeys.v15313, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove155), (EN.Certificate.SharedKeys.v15349, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove144), (EN.Certificate.SharedKeys.v15721, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove145), (EN.Certificate.SharedKeys.v15673, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove161), (EN.Certificate.SharedKeys.v15847, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove234), (EN.Certificate.SharedKeys.v15865, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove148), (EN.Certificate.SharedKeys.v15901, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03680 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-581639) 67108864, #[(⟨5, 511, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15871, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15871, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03682, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove133), (EN.Certificate.SharedKeys.v12160, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove163), (EN.Certificate.SharedKeys.v14063, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove152), (EN.Certificate.SharedKeys.v14133, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove138), (EN.Certificate.SharedKeys.v15270, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove232), (EN.Certificate.SharedKeys.v14265, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove159), (EN.Certificate.SharedKeys.v15299, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove153), (EN.Certificate.SharedKeys.v15342, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove140), (EN.Certificate.SharedKeys.v15715, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove141), (EN.Certificate.SharedKeys.v14365, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove164), (EN.Certificate.SharedKeys.v15526, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove156), (EN.Certificate.SharedKeys.v15585, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove146), (EN.Certificate.SharedKeys.v15827, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove147), (EN.Certificate.SharedKeys.v15673, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove161), (EN.Certificate.SharedKeys.v15847, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove234), (EN.Certificate.SharedKeys.v15865, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove148), (EN.Certificate.SharedKeys.v15901, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03680 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-327497) 33554432, #[(⟨5, 511, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15871, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15871, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03681, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove133), (EN.Certificate.SharedKeys.v12215, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove235), (EN.Certificate.SharedKeys.v14121, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove154), (EN.Certificate.SharedKeys.v14161, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove142), (EN.Certificate.SharedKeys.v15277, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove233), (EN.Certificate.SharedKeys.v14311, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove160), (EN.Certificate.SharedKeys.v15313, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove155), (EN.Certificate.SharedKeys.v15349, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove144), (EN.Certificate.SharedKeys.v15721, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove145), (EN.Certificate.SharedKeys.v14365, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove164), (EN.Certificate.SharedKeys.v15526, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove156), (EN.Certificate.SharedKeys.v15585, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove146), (EN.Certificate.SharedKeys.v15827, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove147), (EN.Certificate.SharedKeys.v15673, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove161), (EN.Certificate.SharedKeys.v15847, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove234), (EN.Certificate.SharedKeys.v15865, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove148), (EN.Certificate.SharedKeys.v15901, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09369 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1207867) 67108864, #[(⟨6, 1791, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09375, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v17897, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove165), (EN.Certificate.SharedKeys.v19846, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove166), (EN.Certificate.SharedKeys.v19854, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove167), (EN.Certificate.SharedKeys.v21070, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove168), (EN.Certificate.SharedKeys.v23119, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove169), (EN.Certificate.SharedKeys.v27240, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove236), (EN.Certificate.SharedKeys.v27248, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove171), (EN.Certificate.SharedKeys.v31248, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (EN.Certificate.SharedKeys.v23129, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove173), (EN.Certificate.SharedKeys.v27241, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove237), (EN.Certificate.SharedKeys.v27250, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove175), (EN.Certificate.SharedKeys.v31249, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove176), (EN.Certificate.SharedKeys.v30712, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove177), (EN.Certificate.SharedKeys.v36985, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove178), (EN.Certificate.SharedKeys.v36991, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove238), (EN.Certificate.SharedKeys.v38108, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v34837, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove181), (EN.Certificate.SharedKeys.v35398, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove182), (EN.Certificate.SharedKeys.v35407, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove183), (EN.Certificate.SharedKeys.v36098, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (EN.Certificate.SharedKeys.v38673, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove185), (EN.Certificate.SharedKeys.v39712, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v39724, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (EN.Certificate.SharedKeys.v40278, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v38674, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove189), (EN.Certificate.SharedKeys.v39713, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (EN.Certificate.SharedKeys.v39725, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove191), (EN.Certificate.SharedKeys.v40279, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40514, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove193), (EN.Certificate.SharedKeys.v40771, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40780, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40872, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09369 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1219479) 67108864, #[(⟨6, 1791, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09374, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v19357, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove197), (EN.Certificate.SharedKeys.v19846, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove166), (EN.Certificate.SharedKeys.v20997, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove198), (EN.Certificate.SharedKeys.v21070, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove168), (EN.Certificate.SharedKeys.v26906, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove199), (EN.Certificate.SharedKeys.v27240, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove236), (EN.Certificate.SharedKeys.v31097, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove200), (EN.Certificate.SharedKeys.v31248, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (EN.Certificate.SharedKeys.v26908, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove201), (EN.Certificate.SharedKeys.v27241, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove237), (EN.Certificate.SharedKeys.v31098, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove202), (EN.Certificate.SharedKeys.v31249, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove176), (EN.Certificate.SharedKeys.v36910, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove203), (EN.Certificate.SharedKeys.v36985, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove178), (EN.Certificate.SharedKeys.v38067, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove204), (EN.Certificate.SharedKeys.v38108, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v35222, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove205), (EN.Certificate.SharedKeys.v35398, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove182), (EN.Certificate.SharedKeys.v35963, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove206), (EN.Certificate.SharedKeys.v36098, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (EN.Certificate.SharedKeys.v39607, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove207), (EN.Certificate.SharedKeys.v39712, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v40202, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (EN.Certificate.SharedKeys.v40278, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v39608, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove209), (EN.Certificate.SharedKeys.v39713, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (EN.Certificate.SharedKeys.v40203, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove210), (EN.Certificate.SharedKeys.v40279, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40695, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove211), (EN.Certificate.SharedKeys.v40771, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40836, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40872, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09369 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-494575) 33554432, #[(⟨6, 1791, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7151, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09373, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v19361, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove213), (EN.Certificate.SharedKeys.v19854, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove167), (EN.Certificate.SharedKeys.v20997, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove198), (EN.Certificate.SharedKeys.v21070, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove168), (EN.Certificate.SharedKeys.v26918, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove214), (EN.Certificate.SharedKeys.v27248, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove171), (EN.Certificate.SharedKeys.v31097, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove200), (EN.Certificate.SharedKeys.v31248, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (EN.Certificate.SharedKeys.v26929, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove215), (EN.Certificate.SharedKeys.v27250, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove175), (EN.Certificate.SharedKeys.v31098, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove202), (EN.Certificate.SharedKeys.v31249, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove176), (EN.Certificate.SharedKeys.v36920, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove216), (EN.Certificate.SharedKeys.v36991, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove238), (EN.Certificate.SharedKeys.v38067, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove204), (EN.Certificate.SharedKeys.v38108, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v35227, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove217), (EN.Certificate.SharedKeys.v35407, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove183), (EN.Certificate.SharedKeys.v35963, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove206), (EN.Certificate.SharedKeys.v36098, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (EN.Certificate.SharedKeys.v39619, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove218), (EN.Certificate.SharedKeys.v39724, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (EN.Certificate.SharedKeys.v40202, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (EN.Certificate.SharedKeys.v40278, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v39620, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove219), (EN.Certificate.SharedKeys.v39725, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove191), (EN.Certificate.SharedKeys.v40203, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove210), (EN.Certificate.SharedKeys.v40279, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40704, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove220), (EN.Certificate.SharedKeys.v40780, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40836, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40872, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09369 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-698465) 33554432, #[(⟨6, 1791, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09372, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v22613, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove222), (EN.Certificate.SharedKeys.v23119, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove169), (EN.Certificate.SharedKeys.v26906, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove199), (EN.Certificate.SharedKeys.v27240, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove236), (EN.Certificate.SharedKeys.v26918, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove214), (EN.Certificate.SharedKeys.v27248, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove171), (EN.Certificate.SharedKeys.v31097, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove200), (EN.Certificate.SharedKeys.v31248, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (EN.Certificate.SharedKeys.v30368, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove223), (EN.Certificate.SharedKeys.v30712, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove177), (EN.Certificate.SharedKeys.v36910, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove203), (EN.Certificate.SharedKeys.v36985, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove178), (EN.Certificate.SharedKeys.v36920, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove216), (EN.Certificate.SharedKeys.v36991, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove238), (EN.Certificate.SharedKeys.v38067, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove204), (EN.Certificate.SharedKeys.v38108, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v38612, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove224), (EN.Certificate.SharedKeys.v38673, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove185), (EN.Certificate.SharedKeys.v39607, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove207), (EN.Certificate.SharedKeys.v39712, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v39619, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove218), (EN.Certificate.SharedKeys.v39724, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (EN.Certificate.SharedKeys.v40202, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (EN.Certificate.SharedKeys.v40278, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v40468, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove225), (EN.Certificate.SharedKeys.v40514, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove193), (EN.Certificate.SharedKeys.v40695, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove211), (EN.Certificate.SharedKeys.v40771, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40704, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove220), (EN.Certificate.SharedKeys.v40780, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40836, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40872, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09369 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-744769) 67108864, #[(⟨6, 1791, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39663, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09371, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v22622, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove239), (EN.Certificate.SharedKeys.v23129, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove173), (EN.Certificate.SharedKeys.v26908, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove201), (EN.Certificate.SharedKeys.v27241, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove237), (EN.Certificate.SharedKeys.v26929, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove215), (EN.Certificate.SharedKeys.v27250, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove175), (EN.Certificate.SharedKeys.v31098, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove202), (EN.Certificate.SharedKeys.v31249, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove176), (EN.Certificate.SharedKeys.v30368, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove223), (EN.Certificate.SharedKeys.v30712, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove177), (EN.Certificate.SharedKeys.v36910, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove203), (EN.Certificate.SharedKeys.v36985, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove178), (EN.Certificate.SharedKeys.v36920, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove216), (EN.Certificate.SharedKeys.v36991, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove238), (EN.Certificate.SharedKeys.v38067, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove204), (EN.Certificate.SharedKeys.v38108, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v38613, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove227), (EN.Certificate.SharedKeys.v38674, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove189), (EN.Certificate.SharedKeys.v39608, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove209), (EN.Certificate.SharedKeys.v39713, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (EN.Certificate.SharedKeys.v39620, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove219), (EN.Certificate.SharedKeys.v39725, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove191), (EN.Certificate.SharedKeys.v40203, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove210), (EN.Certificate.SharedKeys.v40279, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40468, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove225), (EN.Certificate.SharedKeys.v40514, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove193), (EN.Certificate.SharedKeys.v40695, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove211), (EN.Certificate.SharedKeys.v40771, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40704, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove220), (EN.Certificate.SharedKeys.v40780, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40836, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40872, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09369 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2680013) 67108864, #[(⟨6, 1791, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58999, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09370, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v34753, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove226), (EN.Certificate.SharedKeys.v34837, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove181), (EN.Certificate.SharedKeys.v35222, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove205), (EN.Certificate.SharedKeys.v35398, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove182), (EN.Certificate.SharedKeys.v35227, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove217), (EN.Certificate.SharedKeys.v35407, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove183), (EN.Certificate.SharedKeys.v35963, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove206), (EN.Certificate.SharedKeys.v36098, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (EN.Certificate.SharedKeys.v38612, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove224), (EN.Certificate.SharedKeys.v38673, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove185), (EN.Certificate.SharedKeys.v39607, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove207), (EN.Certificate.SharedKeys.v39712, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v39619, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove218), (EN.Certificate.SharedKeys.v39724, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (EN.Certificate.SharedKeys.v40202, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (EN.Certificate.SharedKeys.v40278, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v38613, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove227), (EN.Certificate.SharedKeys.v38674, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove189), (EN.Certificate.SharedKeys.v39608, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove209), (EN.Certificate.SharedKeys.v39713, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (EN.Certificate.SharedKeys.v39620, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove219), (EN.Certificate.SharedKeys.v39725, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove191), (EN.Certificate.SharedKeys.v40203, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove210), (EN.Certificate.SharedKeys.v40279, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40468, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove225), (EN.Certificate.SharedKeys.v40514, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove193), (EN.Certificate.SharedKeys.v40695, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove211), (EN.Certificate.SharedKeys.v40771, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40704, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove220), (EN.Certificate.SharedKeys.v40780, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40836, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40872, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09376 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (72553) 67108864, #[(⟨6, 1791, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114495, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09381, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v17898, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove165), (EN.Certificate.SharedKeys.v19848, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove166), (EN.Certificate.SharedKeys.v19856, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove167), (EN.Certificate.SharedKeys.v21071, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove168), (EN.Certificate.SharedKeys.v23131, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove169), (EN.Certificate.SharedKeys.v27242, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove170), (EN.Certificate.SharedKeys.v27251, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove171), (EN.Certificate.SharedKeys.v31250, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (EN.Certificate.SharedKeys.v23131, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove173), (EN.Certificate.SharedKeys.v27242, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove174), (EN.Certificate.SharedKeys.v27251, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove175), (EN.Certificate.SharedKeys.v31250, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove176), (EN.Certificate.SharedKeys.v30723, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove177), (EN.Certificate.SharedKeys.v36986, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove178), (EN.Certificate.SharedKeys.v36992, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove179), (EN.Certificate.SharedKeys.v38109, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v34836, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove181), (EN.Certificate.SharedKeys.v35397, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove182), (EN.Certificate.SharedKeys.v35406, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove183), (EN.Certificate.SharedKeys.v36097, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (EN.Certificate.SharedKeys.v38675, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove185), (EN.Certificate.SharedKeys.v39714, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v39726, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (EN.Certificate.SharedKeys.v40280, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v38675, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove189), (EN.Certificate.SharedKeys.v39714, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (EN.Certificate.SharedKeys.v39726, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove191), (EN.Certificate.SharedKeys.v40280, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40515, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove193), (EN.Certificate.SharedKeys.v40772, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40781, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40873, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09376 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (223641) 33554432, #[(⟨6, 1791, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114558, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09380, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v19358, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove197), (EN.Certificate.SharedKeys.v19848, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove166), (EN.Certificate.SharedKeys.v20998, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove198), (EN.Certificate.SharedKeys.v21071, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove168), (EN.Certificate.SharedKeys.v26909, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove199), (EN.Certificate.SharedKeys.v27242, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove170), (EN.Certificate.SharedKeys.v31099, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove200), (EN.Certificate.SharedKeys.v31250, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (EN.Certificate.SharedKeys.v26909, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove201), (EN.Certificate.SharedKeys.v27242, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove174), (EN.Certificate.SharedKeys.v31099, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove202), (EN.Certificate.SharedKeys.v31250, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove176), (EN.Certificate.SharedKeys.v36912, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove203), (EN.Certificate.SharedKeys.v36986, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove178), (EN.Certificate.SharedKeys.v38068, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove204), (EN.Certificate.SharedKeys.v38109, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v35221, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove205), (EN.Certificate.SharedKeys.v35397, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove182), (EN.Certificate.SharedKeys.v35962, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove206), (EN.Certificate.SharedKeys.v36097, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (EN.Certificate.SharedKeys.v39609, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove207), (EN.Certificate.SharedKeys.v39714, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v40204, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (EN.Certificate.SharedKeys.v40280, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v39609, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove209), (EN.Certificate.SharedKeys.v39714, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (EN.Certificate.SharedKeys.v40204, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove210), (EN.Certificate.SharedKeys.v40280, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40696, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove211), (EN.Certificate.SharedKeys.v40772, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40837, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40873, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09376 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (280221) 67108864, #[(⟨6, 1791, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7151, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114558, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09379, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v19362, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove213), (EN.Certificate.SharedKeys.v19856, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove167), (EN.Certificate.SharedKeys.v20998, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove198), (EN.Certificate.SharedKeys.v21071, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove168), (EN.Certificate.SharedKeys.v26930, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove214), (EN.Certificate.SharedKeys.v27251, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove171), (EN.Certificate.SharedKeys.v31099, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove200), (EN.Certificate.SharedKeys.v31250, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (EN.Certificate.SharedKeys.v26930, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove215), (EN.Certificate.SharedKeys.v27251, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove175), (EN.Certificate.SharedKeys.v31099, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove202), (EN.Certificate.SharedKeys.v31250, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove176), (EN.Certificate.SharedKeys.v36931, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove216), (EN.Certificate.SharedKeys.v36992, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove179), (EN.Certificate.SharedKeys.v38068, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove204), (EN.Certificate.SharedKeys.v38109, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v35226, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove217), (EN.Certificate.SharedKeys.v35406, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove183), (EN.Certificate.SharedKeys.v35962, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove206), (EN.Certificate.SharedKeys.v36097, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (EN.Certificate.SharedKeys.v39621, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove218), (EN.Certificate.SharedKeys.v39726, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (EN.Certificate.SharedKeys.v40204, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (EN.Certificate.SharedKeys.v40280, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v39621, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove219), (EN.Certificate.SharedKeys.v39726, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove191), (EN.Certificate.SharedKeys.v40204, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove210), (EN.Certificate.SharedKeys.v40280, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40705, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove220), (EN.Certificate.SharedKeys.v40781, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40837, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40873, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09376 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-443905) 67108864, #[(⟨6, 1791, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39663, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09378, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove221), (EN.Certificate.SharedKeys.v22623, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove222), (EN.Certificate.SharedKeys.v23131, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove169), (EN.Certificate.SharedKeys.v26909, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove199), (EN.Certificate.SharedKeys.v27242, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove170), (EN.Certificate.SharedKeys.v26930, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove214), (EN.Certificate.SharedKeys.v27251, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove171), (EN.Certificate.SharedKeys.v31099, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove200), (EN.Certificate.SharedKeys.v31250, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (EN.Certificate.SharedKeys.v30377, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove223), (EN.Certificate.SharedKeys.v30723, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove177), (EN.Certificate.SharedKeys.v36912, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove203), (EN.Certificate.SharedKeys.v36986, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove178), (EN.Certificate.SharedKeys.v36931, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove216), (EN.Certificate.SharedKeys.v36992, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove179), (EN.Certificate.SharedKeys.v38068, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove204), (EN.Certificate.SharedKeys.v38109, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v38614, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove224), (EN.Certificate.SharedKeys.v38675, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove185), (EN.Certificate.SharedKeys.v39609, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove207), (EN.Certificate.SharedKeys.v39714, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v39621, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove218), (EN.Certificate.SharedKeys.v39726, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (EN.Certificate.SharedKeys.v40204, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (EN.Certificate.SharedKeys.v40280, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v40469, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove225), (EN.Certificate.SharedKeys.v40515, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove193), (EN.Certificate.SharedKeys.v40696, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove211), (EN.Certificate.SharedKeys.v40772, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40705, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove220), (EN.Certificate.SharedKeys.v40781, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40837, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40873, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-443905) 67108864, #[(⟨6, 1791, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39663, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09376 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-742335) 67108864, #[(⟨6, 1791, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58999, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113983, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114046, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114046, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09377, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v34752, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove226), (EN.Certificate.SharedKeys.v34836, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove181), (EN.Certificate.SharedKeys.v35221, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove205), (EN.Certificate.SharedKeys.v35397, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove182), (EN.Certificate.SharedKeys.v35226, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove217), (EN.Certificate.SharedKeys.v35406, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove183), (EN.Certificate.SharedKeys.v35962, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove206), (EN.Certificate.SharedKeys.v36097, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (EN.Certificate.SharedKeys.v38614, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove224), (EN.Certificate.SharedKeys.v38675, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove185), (EN.Certificate.SharedKeys.v39609, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove207), (EN.Certificate.SharedKeys.v39714, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v39621, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove218), (EN.Certificate.SharedKeys.v39726, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (EN.Certificate.SharedKeys.v40204, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (EN.Certificate.SharedKeys.v40280, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v38614, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove227), (EN.Certificate.SharedKeys.v38675, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove189), (EN.Certificate.SharedKeys.v39609, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove209), (EN.Certificate.SharedKeys.v39714, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (EN.Certificate.SharedKeys.v39621, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove219), (EN.Certificate.SharedKeys.v39726, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove191), (EN.Certificate.SharedKeys.v40204, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove210), (EN.Certificate.SharedKeys.v40280, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40469, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove225), (EN.Certificate.SharedKeys.v40515, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove193), (EN.Certificate.SharedKeys.v40696, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove211), (EN.Certificate.SharedKeys.v40772, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40705, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove220), (EN.Certificate.SharedKeys.v40781, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40837, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40873, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03657 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-58671) 67108864, #[(⟨5, 511, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 511, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 1791, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8159, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03659, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove133), (EN.Certificate.SharedKeys.v09387, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove158), (EN.Certificate.SharedKeys.v11615, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove151), (EN.Certificate.SharedKeys.v11659, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove136), (EN.Certificate.SharedKeys.v11910, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove137), (EN.Certificate.SharedKeys.v14156, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove159), (EN.Certificate.SharedKeys.v15269, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove153), (EN.Certificate.SharedKeys.v15319, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove140), (EN.Certificate.SharedKeys.v15707, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove141), (EN.Certificate.SharedKeys.v14156, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove160), (EN.Certificate.SharedKeys.v15269, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove155), (EN.Certificate.SharedKeys.v15319, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove144), (EN.Certificate.SharedKeys.v15707, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove145), (EN.Certificate.SharedKeys.v15608, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove161), (EN.Certificate.SharedKeys.v15826, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove157), (EN.Certificate.SharedKeys.v15852, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove148), (EN.Certificate.SharedKeys.v15894, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11440
end
