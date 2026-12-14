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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayCompact.Counts6Part019
public import EN.Certificate.ReplayDegreeMaskMoves.Rows11136
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P007
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
public import ENReplay.Keys.P031
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P036
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P043
public import ENReplay.Keys.P045
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P053
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789
public import ENReplay.Keys.P046
public import ENReplay.Keys.P048
public import ENReplay.Keys.P052

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows11136

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09167 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-17823363) 67108864, #[(⟨6, 1788, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111598, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113656, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09169, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove0), (EN.Certificate.SharedKeys.v21955, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove1), (EN.Certificate.SharedKeys.v22954, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove2), (EN.Certificate.SharedKeys.v26641, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove3), (EN.Certificate.SharedKeys.v27107, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove4), (EN.Certificate.SharedKeys.v26641, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove5), (EN.Certificate.SharedKeys.v27107, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove6), (EN.Certificate.SharedKeys.v31014, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove7), (EN.Certificate.SharedKeys.v31182, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove8), (EN.Certificate.SharedKeys.v25319, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove9), (EN.Certificate.SharedKeys.v30475, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove10), (EN.Certificate.SharedKeys.v35140, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove11), (EN.Certificate.SharedKeys.v36893, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove12), (EN.Certificate.SharedKeys.v35140, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove13), (EN.Certificate.SharedKeys.v36893, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove14), (EN.Certificate.SharedKeys.v38025, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove15), (EN.Certificate.SharedKeys.v38063, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove16), (EN.Certificate.SharedKeys.v32364, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove17), (EN.Certificate.SharedKeys.v38493, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove18), (EN.Certificate.SharedKeys.v39185, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove19), (EN.Certificate.SharedKeys.v39263, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove20), (EN.Certificate.SharedKeys.v39185, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove21), (EN.Certificate.SharedKeys.v39263, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove22), (EN.Certificate.SharedKeys.v39942, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove23), (EN.Certificate.SharedKeys.v40003, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove24), (EN.Certificate.SharedKeys.v35456, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove25), (EN.Certificate.SharedKeys.v40363, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove26), (EN.Certificate.SharedKeys.v40407, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove27), (EN.Certificate.SharedKeys.v40462, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove28), (EN.Certificate.SharedKeys.v40407, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove29), (EN.Certificate.SharedKeys.v40462, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove30), (EN.Certificate.SharedKeys.v40502, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove31), (EN.Certificate.SharedKeys.v40548, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09167 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3938679) 67108864, #[(⟨6, 1788, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48048, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59132, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61176, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09168, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove0), (EN.Certificate.SharedKeys.v30407, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove33), (EN.Certificate.SharedKeys.v34795, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove34), (EN.Certificate.SharedKeys.v34945, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove35), (EN.Certificate.SharedKeys.v35285, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove36), (EN.Certificate.SharedKeys.v34945, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove37), (EN.Certificate.SharedKeys.v35285, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove38), (EN.Certificate.SharedKeys.v35905, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove39), (EN.Certificate.SharedKeys.v36029, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove40), (EN.Certificate.SharedKeys.v32332, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove41), (EN.Certificate.SharedKeys.v38490, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove42), (EN.Certificate.SharedKeys.v39181, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove43), (EN.Certificate.SharedKeys.v39259, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove44), (EN.Certificate.SharedKeys.v39181, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove45), (EN.Certificate.SharedKeys.v39259, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove46), (EN.Certificate.SharedKeys.v39939, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove47), (EN.Certificate.SharedKeys.v40000, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove48), (EN.Certificate.SharedKeys.v32364, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove17), (EN.Certificate.SharedKeys.v38493, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove18), (EN.Certificate.SharedKeys.v39185, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove19), (EN.Certificate.SharedKeys.v39263, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove20), (EN.Certificate.SharedKeys.v39185, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove21), (EN.Certificate.SharedKeys.v39263, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove22), (EN.Certificate.SharedKeys.v39942, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove23), (EN.Certificate.SharedKeys.v40003, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove24), (EN.Certificate.SharedKeys.v35456, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove25), (EN.Certificate.SharedKeys.v40363, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove26), (EN.Certificate.SharedKeys.v40407, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove27), (EN.Certificate.SharedKeys.v40462, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove28), (EN.Certificate.SharedKeys.v40407, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove29), (EN.Certificate.SharedKeys.v40462, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove30), (EN.Certificate.SharedKeys.v40502, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove31), (EN.Certificate.SharedKeys.v40548, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03164 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2107067) 33554432, #[(⟨5, 254, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 1, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1788, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7101, 0, 11, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7101, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8157, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6654, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8159, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03165, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove49), (EN.Certificate.SharedKeys.v09177, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove50), (EN.Certificate.SharedKeys.v12920, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove51), (EN.Certificate.SharedKeys.v12920, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove52), (EN.Certificate.SharedKeys.v14518, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove53), (EN.Certificate.SharedKeys.v11168, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove54), (EN.Certificate.SharedKeys.v14716, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove55), (EN.Certificate.SharedKeys.v14749, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove56), (EN.Certificate.SharedKeys.v15171, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove57), (EN.Certificate.SharedKeys.v11168, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove58), (EN.Certificate.SharedKeys.v14749, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove59), (EN.Certificate.SharedKeys.v14716, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove60), (EN.Certificate.SharedKeys.v15171, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove61), (EN.Certificate.SharedKeys.v11807, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove62), (EN.Certificate.SharedKeys.v15478, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove63), (EN.Certificate.SharedKeys.v15478, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove64), (EN.Certificate.SharedKeys.v15659, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove65)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03164 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3359677) 67108864, #[(⟨5, 254, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 1, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1751, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 0, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8157, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1917, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03167, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove66), (EN.Certificate.SharedKeys.v08380, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove67), (EN.Certificate.SharedKeys.v10462, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove68), (EN.Certificate.SharedKeys.v10497, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove69), (EN.Certificate.SharedKeys.v11506, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove70), (EN.Certificate.SharedKeys.v11024, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove71), (EN.Certificate.SharedKeys.v13861, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove72), (EN.Certificate.SharedKeys.v13861, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove73), (EN.Certificate.SharedKeys.v14351, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove74), (EN.Certificate.SharedKeys.v11168, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove54), (EN.Certificate.SharedKeys.v14716, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove55), (EN.Certificate.SharedKeys.v14749, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove56), (EN.Certificate.SharedKeys.v15171, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove57), (EN.Certificate.SharedKeys.v11807, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove62), (EN.Certificate.SharedKeys.v15478, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove63), (EN.Certificate.SharedKeys.v15478, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove64), (EN.Certificate.SharedKeys.v15659, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove65)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03164 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3359677) 67108864, #[(⟨5, 254, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 1, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1751, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8157, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1917, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 0, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03167, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove66), (EN.Certificate.SharedKeys.v08380, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove67), (EN.Certificate.SharedKeys.v10462, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove68), (EN.Certificate.SharedKeys.v10497, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove69), (EN.Certificate.SharedKeys.v11506, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove70), (EN.Certificate.SharedKeys.v11024, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove71), (EN.Certificate.SharedKeys.v13861, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove72), (EN.Certificate.SharedKeys.v13861, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove73), (EN.Certificate.SharedKeys.v14351, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove74), (EN.Certificate.SharedKeys.v11168, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove54), (EN.Certificate.SharedKeys.v14716, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove55), (EN.Certificate.SharedKeys.v14749, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove56), (EN.Certificate.SharedKeys.v15171, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove57), (EN.Certificate.SharedKeys.v11807, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove62), (EN.Certificate.SharedKeys.v15478, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove63), (EN.Certificate.SharedKeys.v15478, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove64), (EN.Certificate.SharedKeys.v15659, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove65)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03164 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-94553) 8388608, #[(⟨5, 254, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 1, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 0, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7166, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6142, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03171, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove66), (EN.Certificate.SharedKeys.v06691, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove75), (EN.Certificate.SharedKeys.v08091, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove76), (EN.Certificate.SharedKeys.v10462, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove68), (EN.Certificate.SharedKeys.v11506, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove70), (EN.Certificate.SharedKeys.v10497, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove77), (EN.Certificate.SharedKeys.v11506, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove78), (EN.Certificate.SharedKeys.v13861, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove72), (EN.Certificate.SharedKeys.v14351, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove74), (EN.Certificate.SharedKeys.v12920, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove51), (EN.Certificate.SharedKeys.v14518, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove53), (EN.Certificate.SharedKeys.v14716, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove55), (EN.Certificate.SharedKeys.v15171, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove57), (EN.Certificate.SharedKeys.v14749, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove59), (EN.Certificate.SharedKeys.v15171, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove61), (EN.Certificate.SharedKeys.v15478, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove63), (EN.Certificate.SharedKeys.v15659, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove65)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03164 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-94553) 8388608, #[(⟨5, 254, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 1, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 0, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7166, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6142, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03171, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove66), (EN.Certificate.SharedKeys.v06691, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove75), (EN.Certificate.SharedKeys.v08091, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove76), (EN.Certificate.SharedKeys.v10462, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove68), (EN.Certificate.SharedKeys.v11506, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove70), (EN.Certificate.SharedKeys.v10497, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove77), (EN.Certificate.SharedKeys.v11506, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove78), (EN.Certificate.SharedKeys.v13861, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove72), (EN.Certificate.SharedKeys.v14351, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove74), (EN.Certificate.SharedKeys.v12920, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove51), (EN.Certificate.SharedKeys.v14518, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove53), (EN.Certificate.SharedKeys.v14716, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove55), (EN.Certificate.SharedKeys.v15171, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove57), (EN.Certificate.SharedKeys.v14749, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove59), (EN.Certificate.SharedKeys.v15171, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove61), (EN.Certificate.SharedKeys.v15478, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove63), (EN.Certificate.SharedKeys.v15659, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove65)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09173 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2211499) 33554432, #[(⟨6, 1788, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15356, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48051, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113657, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61180, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114489, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114495, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09177, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove0), (EN.Certificate.SharedKeys.v17866, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove79), (EN.Certificate.SharedKeys.v19755, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove80), (EN.Certificate.SharedKeys.v19755, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove81), (EN.Certificate.SharedKeys.v21040, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove82), (EN.Certificate.SharedKeys.v22947, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove83), (EN.Certificate.SharedKeys.v27096, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove84), (EN.Certificate.SharedKeys.v27105, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove85), (EN.Certificate.SharedKeys.v31179, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove86), (EN.Certificate.SharedKeys.v22947, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove87), (EN.Certificate.SharedKeys.v27105, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove4), (EN.Certificate.SharedKeys.v27096, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove6), (EN.Certificate.SharedKeys.v31179, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove88), (EN.Certificate.SharedKeys.v30478, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove10), (EN.Certificate.SharedKeys.v36895, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove12), (EN.Certificate.SharedKeys.v36895, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove89), (EN.Certificate.SharedKeys.v38064, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove16), (EN.Certificate.SharedKeys.v34796, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove34), (EN.Certificate.SharedKeys.v35286, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove36), (EN.Certificate.SharedKeys.v35286, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove90), (EN.Certificate.SharedKeys.v36030, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove40), (EN.Certificate.SharedKeys.v38491, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove42), (EN.Certificate.SharedKeys.v39260, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove44), (EN.Certificate.SharedKeys.v39262, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove46), (EN.Certificate.SharedKeys.v40001, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove48), (EN.Certificate.SharedKeys.v38491, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove91), (EN.Certificate.SharedKeys.v39262, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove20), (EN.Certificate.SharedKeys.v39260, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove22), (EN.Certificate.SharedKeys.v40001, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove92), (EN.Certificate.SharedKeys.v40364, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove26), (EN.Certificate.SharedKeys.v40463, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove28), (EN.Certificate.SharedKeys.v40463, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove93), (EN.Certificate.SharedKeys.v40549, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09173 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-876263) 16777216, #[(⟨6, 1788, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44010, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114040, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09176, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove94), (EN.Certificate.SharedKeys.v18872, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove95), (EN.Certificate.SharedKeys.v19755, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove80), (EN.Certificate.SharedKeys.v20949, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove96), (EN.Certificate.SharedKeys.v21040, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove82), (EN.Certificate.SharedKeys.v26630, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove97), (EN.Certificate.SharedKeys.v27096, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove84), (EN.Certificate.SharedKeys.v31006, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove98), (EN.Certificate.SharedKeys.v31179, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove86), (EN.Certificate.SharedKeys.v26639, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove3), (EN.Certificate.SharedKeys.v27105, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove4), (EN.Certificate.SharedKeys.v31006, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove99), (EN.Certificate.SharedKeys.v31179, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove88), (EN.Certificate.SharedKeys.v35143, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove11), (EN.Certificate.SharedKeys.v36895, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove12), (EN.Certificate.SharedKeys.v38026, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove15), (EN.Certificate.SharedKeys.v38064, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove16), (EN.Certificate.SharedKeys.v34946, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove35), (EN.Certificate.SharedKeys.v35286, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove36), (EN.Certificate.SharedKeys.v35906, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove39), (EN.Certificate.SharedKeys.v36030, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove40), (EN.Certificate.SharedKeys.v39182, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove43), (EN.Certificate.SharedKeys.v39260, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove44), (EN.Certificate.SharedKeys.v39940, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove47), (EN.Certificate.SharedKeys.v40001, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove48), (EN.Certificate.SharedKeys.v39184, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove19), (EN.Certificate.SharedKeys.v39262, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove20), (EN.Certificate.SharedKeys.v39940, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove100), (EN.Certificate.SharedKeys.v40001, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove92), (EN.Certificate.SharedKeys.v40408, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove27), (EN.Certificate.SharedKeys.v40463, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove28), (EN.Certificate.SharedKeys.v40503, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove31), (EN.Certificate.SharedKeys.v40549, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09173 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-876263) 16777216, #[(⟨6, 1788, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44010, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114040, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09176, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove94), (EN.Certificate.SharedKeys.v18872, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove95), (EN.Certificate.SharedKeys.v19755, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove80), (EN.Certificate.SharedKeys.v20949, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove96), (EN.Certificate.SharedKeys.v21040, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove82), (EN.Certificate.SharedKeys.v26630, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove97), (EN.Certificate.SharedKeys.v27096, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove84), (EN.Certificate.SharedKeys.v31006, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove98), (EN.Certificate.SharedKeys.v31179, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove86), (EN.Certificate.SharedKeys.v26639, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove3), (EN.Certificate.SharedKeys.v27105, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove4), (EN.Certificate.SharedKeys.v31006, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove99), (EN.Certificate.SharedKeys.v31179, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove88), (EN.Certificate.SharedKeys.v35143, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove11), (EN.Certificate.SharedKeys.v36895, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove12), (EN.Certificate.SharedKeys.v38026, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove15), (EN.Certificate.SharedKeys.v38064, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove16), (EN.Certificate.SharedKeys.v34946, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove35), (EN.Certificate.SharedKeys.v35286, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove36), (EN.Certificate.SharedKeys.v35906, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove39), (EN.Certificate.SharedKeys.v36030, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove40), (EN.Certificate.SharedKeys.v39182, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove43), (EN.Certificate.SharedKeys.v39260, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove44), (EN.Certificate.SharedKeys.v39940, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove47), (EN.Certificate.SharedKeys.v40001, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove48), (EN.Certificate.SharedKeys.v39184, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove19), (EN.Certificate.SharedKeys.v39262, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove20), (EN.Certificate.SharedKeys.v39940, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove100), (EN.Certificate.SharedKeys.v40001, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove92), (EN.Certificate.SharedKeys.v40408, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove27), (EN.Certificate.SharedKeys.v40463, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove28), (EN.Certificate.SharedKeys.v40503, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove31), (EN.Certificate.SharedKeys.v40549, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09173 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2147695) 16777216, #[(⟨6, 1788, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111598, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113656, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09175, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove94), (EN.Certificate.SharedKeys.v21940, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove101), (EN.Certificate.SharedKeys.v22947, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove83), (EN.Certificate.SharedKeys.v26630, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove97), (EN.Certificate.SharedKeys.v27096, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove84), (EN.Certificate.SharedKeys.v26639, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove102), (EN.Certificate.SharedKeys.v27105, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove85), (EN.Certificate.SharedKeys.v31006, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove98), (EN.Certificate.SharedKeys.v31179, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove86), (EN.Certificate.SharedKeys.v25322, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove9), (EN.Certificate.SharedKeys.v30478, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove10), (EN.Certificate.SharedKeys.v35143, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove11), (EN.Certificate.SharedKeys.v36895, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove12), (EN.Certificate.SharedKeys.v35143, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove103), (EN.Certificate.SharedKeys.v36895, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove89), (EN.Certificate.SharedKeys.v38026, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove15), (EN.Certificate.SharedKeys.v38064, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove16), (EN.Certificate.SharedKeys.v32338, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove41), (EN.Certificate.SharedKeys.v38491, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove42), (EN.Certificate.SharedKeys.v39182, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove43), (EN.Certificate.SharedKeys.v39260, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove44), (EN.Certificate.SharedKeys.v39184, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove45), (EN.Certificate.SharedKeys.v39262, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove46), (EN.Certificate.SharedKeys.v39940, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove47), (EN.Certificate.SharedKeys.v40001, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove48), (EN.Certificate.SharedKeys.v35459, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove25), (EN.Certificate.SharedKeys.v40364, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove26), (EN.Certificate.SharedKeys.v40408, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove27), (EN.Certificate.SharedKeys.v40463, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove28), (EN.Certificate.SharedKeys.v40408, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove104), (EN.Certificate.SharedKeys.v40463, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove93), (EN.Certificate.SharedKeys.v40503, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove31), (EN.Certificate.SharedKeys.v40549, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09173 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2147695) 16777216, #[(⟨6, 1788, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111598, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113656, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09175, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove94), (EN.Certificate.SharedKeys.v21940, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove101), (EN.Certificate.SharedKeys.v22947, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove83), (EN.Certificate.SharedKeys.v26630, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove97), (EN.Certificate.SharedKeys.v27096, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove84), (EN.Certificate.SharedKeys.v26639, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove102), (EN.Certificate.SharedKeys.v27105, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove85), (EN.Certificate.SharedKeys.v31006, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove98), (EN.Certificate.SharedKeys.v31179, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove86), (EN.Certificate.SharedKeys.v25322, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove9), (EN.Certificate.SharedKeys.v30478, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove10), (EN.Certificate.SharedKeys.v35143, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove11), (EN.Certificate.SharedKeys.v36895, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove12), (EN.Certificate.SharedKeys.v35143, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove103), (EN.Certificate.SharedKeys.v36895, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove89), (EN.Certificate.SharedKeys.v38026, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove15), (EN.Certificate.SharedKeys.v38064, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove16), (EN.Certificate.SharedKeys.v32338, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove41), (EN.Certificate.SharedKeys.v38491, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove42), (EN.Certificate.SharedKeys.v39182, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove43), (EN.Certificate.SharedKeys.v39260, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove44), (EN.Certificate.SharedKeys.v39184, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove45), (EN.Certificate.SharedKeys.v39262, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove46), (EN.Certificate.SharedKeys.v39940, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove47), (EN.Certificate.SharedKeys.v40001, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove48), (EN.Certificate.SharedKeys.v35459, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove25), (EN.Certificate.SharedKeys.v40364, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove26), (EN.Certificate.SharedKeys.v40408, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove27), (EN.Certificate.SharedKeys.v40463, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove28), (EN.Certificate.SharedKeys.v40408, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove104), (EN.Certificate.SharedKeys.v40463, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove93), (EN.Certificate.SharedKeys.v40503, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove31), (EN.Certificate.SharedKeys.v40549, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09173 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-956979) 4194304, #[(⟨6, 1788, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48048, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59132, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61176, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113977, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114040, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114040, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59324, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09174, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove0), (EN.Certificate.SharedKeys.v30410, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove33), (EN.Certificate.SharedKeys.v34796, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove34), (EN.Certificate.SharedKeys.v34946, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove35), (EN.Certificate.SharedKeys.v35286, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove36), (EN.Certificate.SharedKeys.v34946, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove105), (EN.Certificate.SharedKeys.v35286, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove90), (EN.Certificate.SharedKeys.v35906, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove39), (EN.Certificate.SharedKeys.v36030, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove40), (EN.Certificate.SharedKeys.v32338, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove41), (EN.Certificate.SharedKeys.v38491, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove42), (EN.Certificate.SharedKeys.v39182, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove43), (EN.Certificate.SharedKeys.v39260, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove44), (EN.Certificate.SharedKeys.v39184, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove45), (EN.Certificate.SharedKeys.v39262, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove46), (EN.Certificate.SharedKeys.v39940, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove47), (EN.Certificate.SharedKeys.v40001, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove48), (EN.Certificate.SharedKeys.v32338, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove106), (EN.Certificate.SharedKeys.v38491, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove91), (EN.Certificate.SharedKeys.v39184, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove19), (EN.Certificate.SharedKeys.v39262, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove20), (EN.Certificate.SharedKeys.v39182, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove21), (EN.Certificate.SharedKeys.v39260, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove22), (EN.Certificate.SharedKeys.v39940, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove100), (EN.Certificate.SharedKeys.v40001, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove92), (EN.Certificate.SharedKeys.v35459, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove25), (EN.Certificate.SharedKeys.v40364, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove26), (EN.Certificate.SharedKeys.v40408, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove27), (EN.Certificate.SharedKeys.v40463, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove28), (EN.Certificate.SharedKeys.v40408, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove104), (EN.Certificate.SharedKeys.v40463, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove93), (EN.Certificate.SharedKeys.v40503, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove31), (EN.Certificate.SharedKeys.v40549, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03527 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-625161) 67108864, #[(⟨5, 495, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15870, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03530, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v09183, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove108), (EN.Certificate.SharedKeys.v11260, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove109), (EN.Certificate.SharedKeys.v11486, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove110), (EN.Certificate.SharedKeys.v11835, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove111), (EN.Certificate.SharedKeys.v13667, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove112), (EN.Certificate.SharedKeys.v14885, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove113), (EN.Certificate.SharedKeys.v15132, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove114), (EN.Certificate.SharedKeys.v15513, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v13667, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove116), (EN.Certificate.SharedKeys.v14885, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove117), (EN.Certificate.SharedKeys.v15132, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove118), (EN.Certificate.SharedKeys.v15513, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove119), (EN.Certificate.SharedKeys.v15242, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove120), (EN.Certificate.SharedKeys.v15568, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (EN.Certificate.SharedKeys.v15801, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove122), (EN.Certificate.SharedKeys.v15835, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03527 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-73081) 8388608, #[(⟨5, 495, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7103, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8159, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03534, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v08482, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove124), (EN.Certificate.SharedKeys.v11260, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove109), (EN.Certificate.SharedKeys.v11304, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove125), (EN.Certificate.SharedKeys.v11835, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove111), (EN.Certificate.SharedKeys.v11343, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove126), (EN.Certificate.SharedKeys.v14885, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove113), (EN.Certificate.SharedKeys.v14958, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove127), (EN.Certificate.SharedKeys.v15513, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v11343, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove128), (EN.Certificate.SharedKeys.v14885, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove117), (EN.Certificate.SharedKeys.v14958, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove129), (EN.Certificate.SharedKeys.v15513, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove119), (EN.Certificate.SharedKeys.v11861, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove130), (EN.Certificate.SharedKeys.v15568, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (EN.Certificate.SharedKeys.v15610, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15835, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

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
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03527 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-499791) 33554432, #[(⟨5, 495, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 1789, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7166, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8159, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15870, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03529, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v09301, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove132), (EN.Certificate.SharedKeys.v11304, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove125), (EN.Certificate.SharedKeys.v11486, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove110), (EN.Certificate.SharedKeys.v11835, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove111), (EN.Certificate.SharedKeys.v13805, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove133), (EN.Certificate.SharedKeys.v14958, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove127), (EN.Certificate.SharedKeys.v15132, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove114), (EN.Certificate.SharedKeys.v15513, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v13805, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove134), (EN.Certificate.SharedKeys.v14958, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove129), (EN.Certificate.SharedKeys.v15132, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove118), (EN.Certificate.SharedKeys.v15513, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove119), (EN.Certificate.SharedKeys.v15251, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove135), (EN.Certificate.SharedKeys.v15610, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15801, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove122), (EN.Certificate.SharedKeys.v15835, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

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

end EN.Certificate.ReplayDegreeRows.Rows11136
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11152

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03527 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-454853) 67108864, #[(⟨5, 495, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1789, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15870, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03528, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove136), (EN.Certificate.SharedKeys.v09321, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove137), (EN.Certificate.SharedKeys.v11343, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove126), (EN.Certificate.SharedKeys.v13667, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove112), (EN.Certificate.SharedKeys.v14885, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove113), (EN.Certificate.SharedKeys.v13805, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove133), (EN.Certificate.SharedKeys.v14958, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove127), (EN.Certificate.SharedKeys.v15132, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove114), (EN.Certificate.SharedKeys.v15513, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v11598, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove138), (EN.Certificate.SharedKeys.v11861, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove130), (EN.Certificate.SharedKeys.v15242, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove120), (EN.Certificate.SharedKeys.v15568, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (EN.Certificate.SharedKeys.v15251, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove135), (EN.Certificate.SharedKeys.v15610, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15801, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove122), (EN.Certificate.SharedKeys.v15835, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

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

noncomputable def row1 : WeightedRow := ⟨mkRat (-454853) 67108864, #[(⟨5, 495, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1789, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15870, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09178 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-585887) 67108864, #[(⟨6, 1789, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44027, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114043, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114045, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09183, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v17867, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove140), (EN.Certificate.SharedKeys.v19760, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove141), (EN.Certificate.SharedKeys.v19802, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove142), (EN.Certificate.SharedKeys.v21041, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (EN.Certificate.SharedKeys.v23021, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove144), (EN.Certificate.SharedKeys.v27118, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (EN.Certificate.SharedKeys.v27196, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove146), (EN.Certificate.SharedKeys.v31185, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v23021, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove148), (EN.Certificate.SharedKeys.v27118, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (EN.Certificate.SharedKeys.v27196, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove150), (EN.Certificate.SharedKeys.v31185, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v30597, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (EN.Certificate.SharedKeys.v36909, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v36964, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove154), (EN.Certificate.SharedKeys.v38065, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v34799, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove156), (EN.Certificate.SharedKeys.v35292, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (EN.Certificate.SharedKeys.v35343, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (EN.Certificate.SharedKeys.v36033, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v38544, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (EN.Certificate.SharedKeys.v39358, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v39527, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40109, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v38544, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (EN.Certificate.SharedKeys.v39358, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v39527, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40109, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40420, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40591, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40662, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40807, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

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
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09178 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (1175111) 67108864, #[(⟨6, 1789, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44027, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114043, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114170, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09182, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v18886, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove172), (EN.Certificate.SharedKeys.v19760, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove141), (EN.Certificate.SharedKeys.v20953, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove173), (EN.Certificate.SharedKeys.v21041, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (EN.Certificate.SharedKeys.v26652, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove174), (EN.Certificate.SharedKeys.v27118, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (EN.Certificate.SharedKeys.v31017, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (EN.Certificate.SharedKeys.v31185, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v26652, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove176), (EN.Certificate.SharedKeys.v27118, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (EN.Certificate.SharedKeys.v31017, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (EN.Certificate.SharedKeys.v31185, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v35649, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (EN.Certificate.SharedKeys.v36909, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v38027, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38065, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v34961, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove180), (EN.Certificate.SharedKeys.v35292, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (EN.Certificate.SharedKeys.v35909, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (EN.Certificate.SharedKeys.v36033, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v39267, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (EN.Certificate.SharedKeys.v39358, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v40004, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40109, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v39267, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (EN.Certificate.SharedKeys.v39358, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v40004, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40109, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40550, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40591, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40731, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40807, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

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
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09178 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (23385) 33554432, #[(⟨6, 1789, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7150, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111598, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114045, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114170, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114556, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09181, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v19335, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove188), (EN.Certificate.SharedKeys.v19802, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove142), (EN.Certificate.SharedKeys.v20953, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove173), (EN.Certificate.SharedKeys.v21041, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (EN.Certificate.SharedKeys.v26850, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove189), (EN.Certificate.SharedKeys.v27196, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove146), (EN.Certificate.SharedKeys.v31017, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (EN.Certificate.SharedKeys.v31185, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v26850, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove190), (EN.Certificate.SharedKeys.v27196, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove150), (EN.Certificate.SharedKeys.v31017, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (EN.Certificate.SharedKeys.v31185, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v36875, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (EN.Certificate.SharedKeys.v36964, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove154), (EN.Certificate.SharedKeys.v38027, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38065, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v35194, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove192), (EN.Certificate.SharedKeys.v35343, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (EN.Certificate.SharedKeys.v35909, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (EN.Certificate.SharedKeys.v36033, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v39436, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (EN.Certificate.SharedKeys.v39527, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40004, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40109, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v39436, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (EN.Certificate.SharedKeys.v39527, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40004, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40109, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40625, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40662, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40731, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40807, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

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
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09178 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (563305) 67108864, #[(⟨6, 1789, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39659, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09180, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove196), (EN.Certificate.SharedKeys.v22553, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove197), (EN.Certificate.SharedKeys.v23021, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove144), (EN.Certificate.SharedKeys.v26652, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove174), (EN.Certificate.SharedKeys.v27118, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (EN.Certificate.SharedKeys.v26850, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove189), (EN.Certificate.SharedKeys.v27196, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove146), (EN.Certificate.SharedKeys.v31017, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (EN.Certificate.SharedKeys.v31185, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v28951, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove198), (EN.Certificate.SharedKeys.v30597, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (EN.Certificate.SharedKeys.v35649, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (EN.Certificate.SharedKeys.v36909, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v36875, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (EN.Certificate.SharedKeys.v36964, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove154), (EN.Certificate.SharedKeys.v38027, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38065, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v38494, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove199), (EN.Certificate.SharedKeys.v38544, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (EN.Certificate.SharedKeys.v39267, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (EN.Certificate.SharedKeys.v39358, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v39436, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (EN.Certificate.SharedKeys.v39527, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40004, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40109, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v40365, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (EN.Certificate.SharedKeys.v40420, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40550, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40591, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40625, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40662, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40731, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40807, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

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

noncomputable def row6 : WeightedRow := ⟨mkRat (563305) 67108864, #[(⟨6, 1789, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39659, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09178 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-64821) 8388608, #[(⟨6, 1789, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58997, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113979, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114042, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114043, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114044, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114045, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114170, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114490, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09179, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v34716, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove201), (EN.Certificate.SharedKeys.v34799, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove156), (EN.Certificate.SharedKeys.v34961, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove180), (EN.Certificate.SharedKeys.v35292, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (EN.Certificate.SharedKeys.v35194, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove192), (EN.Certificate.SharedKeys.v35343, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (EN.Certificate.SharedKeys.v35909, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (EN.Certificate.SharedKeys.v36033, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v38494, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove199), (EN.Certificate.SharedKeys.v38544, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (EN.Certificate.SharedKeys.v39267, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (EN.Certificate.SharedKeys.v39358, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v39436, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (EN.Certificate.SharedKeys.v39527, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40004, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40109, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v38494, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove202), (EN.Certificate.SharedKeys.v38544, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (EN.Certificate.SharedKeys.v39267, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (EN.Certificate.SharedKeys.v39358, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v39436, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (EN.Certificate.SharedKeys.v39527, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40004, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40109, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40365, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (EN.Certificate.SharedKeys.v40420, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40550, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40591, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40625, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40662, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40731, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40807, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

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
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03571 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1533653) 67108864, #[(⟨5, 495, 0, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15870, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03575, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v09190, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove108), (EN.Certificate.SharedKeys.v11286, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove109), (EN.Certificate.SharedKeys.v11493, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove110), (EN.Certificate.SharedKeys.v11851, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove111), (EN.Certificate.SharedKeys.v13634, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove112), (EN.Certificate.SharedKeys.v14918, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove113), (EN.Certificate.SharedKeys.v15137, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove114), (EN.Certificate.SharedKeys.v15538, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v13674, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove116), (EN.Certificate.SharedKeys.v14925, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove117), (EN.Certificate.SharedKeys.v15151, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove118), (EN.Certificate.SharedKeys.v15544, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove119), (EN.Certificate.SharedKeys.v15180, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove203), (EN.Certificate.SharedKeys.v15585, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (EN.Certificate.SharedKeys.v15811, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove204), (EN.Certificate.SharedKeys.v15865, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03571 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1030873) 67108864, #[(⟨5, 495, 0, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03580, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v08505, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove124), (EN.Certificate.SharedKeys.v11286, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove109), (EN.Certificate.SharedKeys.v11337, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove125), (EN.Certificate.SharedKeys.v11851, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove111), (EN.Certificate.SharedKeys.v11363, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove126), (EN.Certificate.SharedKeys.v14918, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove113), (EN.Certificate.SharedKeys.v14998, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove127), (EN.Certificate.SharedKeys.v15538, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v11384, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove128), (EN.Certificate.SharedKeys.v14925, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove117), (EN.Certificate.SharedKeys.v15012, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove129), (EN.Certificate.SharedKeys.v15544, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove119), (EN.Certificate.SharedKeys.v11871, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove130), (EN.Certificate.SharedKeys.v15585, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (EN.Certificate.SharedKeys.v15622, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15865, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03571 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-23341) 4194304, #[(⟨5, 495, 0, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 1789, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03574, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v09315, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove132), (EN.Certificate.SharedKeys.v11337, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove125), (EN.Certificate.SharedKeys.v11493, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove110), (EN.Certificate.SharedKeys.v11851, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove111), (EN.Certificate.SharedKeys.v13757, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove205), (EN.Certificate.SharedKeys.v14998, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove127), (EN.Certificate.SharedKeys.v15137, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove114), (EN.Certificate.SharedKeys.v15538, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v13817, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove134), (EN.Certificate.SharedKeys.v15012, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove129), (EN.Certificate.SharedKeys.v15151, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove118), (EN.Certificate.SharedKeys.v15544, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove119), (EN.Certificate.SharedKeys.v15235, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove206), (EN.Certificate.SharedKeys.v15622, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15811, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove204), (EN.Certificate.SharedKeys.v15865, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03571 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-85863) 33554432, #[(⟨5, 495, 0, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03573, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v09247, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove137), (EN.Certificate.SharedKeys.v11363, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove126), (EN.Certificate.SharedKeys.v13634, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove112), (EN.Certificate.SharedKeys.v14918, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove113), (EN.Certificate.SharedKeys.v13757, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove205), (EN.Certificate.SharedKeys.v14998, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove127), (EN.Certificate.SharedKeys.v15137, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove114), (EN.Certificate.SharedKeys.v15538, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v11566, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove138), (EN.Certificate.SharedKeys.v11871, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove130), (EN.Certificate.SharedKeys.v15180, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove203), (EN.Certificate.SharedKeys.v15585, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (EN.Certificate.SharedKeys.v15235, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove206), (EN.Certificate.SharedKeys.v15622, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15811, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove204), (EN.Certificate.SharedKeys.v15865, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03571 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-466203) 16777216, #[(⟨5, 495, 0, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1789, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03572, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v09334, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove207), (EN.Certificate.SharedKeys.v11384, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove128), (EN.Certificate.SharedKeys.v13674, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove116), (EN.Certificate.SharedKeys.v14925, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove117), (EN.Certificate.SharedKeys.v13817, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove134), (EN.Certificate.SharedKeys.v15012, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove129), (EN.Certificate.SharedKeys.v15151, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove118), (EN.Certificate.SharedKeys.v15544, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove119), (EN.Certificate.SharedKeys.v11566, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove138), (EN.Certificate.SharedKeys.v11871, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove130), (EN.Certificate.SharedKeys.v15180, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove203), (EN.Certificate.SharedKeys.v15585, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (EN.Certificate.SharedKeys.v15235, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove206), (EN.Certificate.SharedKeys.v15622, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15811, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove204), (EN.Certificate.SharedKeys.v15865, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09184 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-385051) 16777216, #[(⟨6, 1789, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09190, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v17868, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove140), (EN.Certificate.SharedKeys.v19761, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove141), (EN.Certificate.SharedKeys.v19803, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove142), (EN.Certificate.SharedKeys.v21042, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (EN.Certificate.SharedKeys.v23011, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove144), (EN.Certificate.SharedKeys.v27119, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (EN.Certificate.SharedKeys.v27197, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove146), (EN.Certificate.SharedKeys.v31186, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v23022, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove148), (EN.Certificate.SharedKeys.v27120, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (EN.Certificate.SharedKeys.v27199, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove150), (EN.Certificate.SharedKeys.v31187, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v30587, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (EN.Certificate.SharedKeys.v36910, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v36966, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove208), (EN.Certificate.SharedKeys.v38067, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v34801, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove156), (EN.Certificate.SharedKeys.v35295, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (EN.Certificate.SharedKeys.v35346, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (EN.Certificate.SharedKeys.v36036, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v38545, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (EN.Certificate.SharedKeys.v39359, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v39528, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40110, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v38546, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (EN.Certificate.SharedKeys.v39360, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v39529, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40111, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40421, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40592, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40663, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40808, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09184 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-556537) 67108864, #[(⟨6, 1789, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09189, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v18890, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove172), (EN.Certificate.SharedKeys.v19761, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove141), (EN.Certificate.SharedKeys.v20954, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove173), (EN.Certificate.SharedKeys.v21042, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (EN.Certificate.SharedKeys.v26653, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove174), (EN.Certificate.SharedKeys.v27119, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (EN.Certificate.SharedKeys.v31018, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (EN.Certificate.SharedKeys.v31186, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v26654, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove176), (EN.Certificate.SharedKeys.v27120, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (EN.Certificate.SharedKeys.v31019, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (EN.Certificate.SharedKeys.v31187, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v35651, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (EN.Certificate.SharedKeys.v36910, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v38028, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38067, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v34966, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove180), (EN.Certificate.SharedKeys.v35295, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (EN.Certificate.SharedKeys.v35911, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (EN.Certificate.SharedKeys.v36036, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v39268, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (EN.Certificate.SharedKeys.v39359, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v40005, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40110, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v39269, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (EN.Certificate.SharedKeys.v39360, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v40006, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40111, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40551, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40592, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40732, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40808, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09184 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1045269) 67108864, #[(⟨6, 1789, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7150, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09188, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v19336, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove188), (EN.Certificate.SharedKeys.v19803, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove142), (EN.Certificate.SharedKeys.v20954, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove173), (EN.Certificate.SharedKeys.v21042, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (EN.Certificate.SharedKeys.v26840, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove189), (EN.Certificate.SharedKeys.v27197, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove146), (EN.Certificate.SharedKeys.v31018, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (EN.Certificate.SharedKeys.v31186, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v26851, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove190), (EN.Certificate.SharedKeys.v27199, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove150), (EN.Certificate.SharedKeys.v31019, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (EN.Certificate.SharedKeys.v31187, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v36865, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (EN.Certificate.SharedKeys.v36966, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove208), (EN.Certificate.SharedKeys.v38028, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38067, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v35196, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove192), (EN.Certificate.SharedKeys.v35346, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (EN.Certificate.SharedKeys.v35911, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (EN.Certificate.SharedKeys.v36036, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v39437, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (EN.Certificate.SharedKeys.v39528, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40005, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40110, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v39438, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (EN.Certificate.SharedKeys.v39529, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40006, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40111, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40626, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40663, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40732, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40808, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11152
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11168

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09184 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1516041) 67108864, #[(⟨6, 1789, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39659, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09187, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v22548, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove197), (EN.Certificate.SharedKeys.v23011, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove144), (EN.Certificate.SharedKeys.v26653, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove174), (EN.Certificate.SharedKeys.v27119, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (EN.Certificate.SharedKeys.v26840, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove189), (EN.Certificate.SharedKeys.v27197, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove146), (EN.Certificate.SharedKeys.v31018, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (EN.Certificate.SharedKeys.v31186, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v28927, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove198), (EN.Certificate.SharedKeys.v30587, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (EN.Certificate.SharedKeys.v35651, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (EN.Certificate.SharedKeys.v36910, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v36865, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (EN.Certificate.SharedKeys.v36966, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove208), (EN.Certificate.SharedKeys.v38028, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38067, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v38495, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove199), (EN.Certificate.SharedKeys.v38545, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (EN.Certificate.SharedKeys.v39268, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (EN.Certificate.SharedKeys.v39359, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v39437, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (EN.Certificate.SharedKeys.v39528, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40005, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40110, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v40366, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (EN.Certificate.SharedKeys.v40421, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40551, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40592, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40626, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40663, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40732, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40808, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09184 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2355989) 67108864, #[(⟨6, 1789, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39659, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09186, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v22554, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove209), (EN.Certificate.SharedKeys.v23022, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove148), (EN.Certificate.SharedKeys.v26654, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove176), (EN.Certificate.SharedKeys.v27120, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (EN.Certificate.SharedKeys.v26851, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove190), (EN.Certificate.SharedKeys.v27199, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove150), (EN.Certificate.SharedKeys.v31019, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (EN.Certificate.SharedKeys.v31187, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v28927, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove198), (EN.Certificate.SharedKeys.v30587, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (EN.Certificate.SharedKeys.v35651, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (EN.Certificate.SharedKeys.v36910, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v36865, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (EN.Certificate.SharedKeys.v36966, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove208), (EN.Certificate.SharedKeys.v38028, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38067, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v38496, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove202), (EN.Certificate.SharedKeys.v38546, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (EN.Certificate.SharedKeys.v39269, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (EN.Certificate.SharedKeys.v39360, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v39438, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (EN.Certificate.SharedKeys.v39529, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40006, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40111, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40366, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (EN.Certificate.SharedKeys.v40421, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40551, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40592, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40626, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40663, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40732, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40808, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09184 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1940857) 67108864, #[(⟨6, 1789, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58997, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09185, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v34718, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove201), (EN.Certificate.SharedKeys.v34801, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove156), (EN.Certificate.SharedKeys.v34966, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove180), (EN.Certificate.SharedKeys.v35295, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (EN.Certificate.SharedKeys.v35196, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove192), (EN.Certificate.SharedKeys.v35346, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (EN.Certificate.SharedKeys.v35911, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (EN.Certificate.SharedKeys.v36036, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v38495, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove199), (EN.Certificate.SharedKeys.v38545, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (EN.Certificate.SharedKeys.v39268, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (EN.Certificate.SharedKeys.v39359, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v39437, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (EN.Certificate.SharedKeys.v39528, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40005, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40110, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v38496, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove202), (EN.Certificate.SharedKeys.v38546, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (EN.Certificate.SharedKeys.v39269, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (EN.Certificate.SharedKeys.v39360, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v39438, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (EN.Certificate.SharedKeys.v39529, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40006, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40111, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40366, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (EN.Certificate.SharedKeys.v40421, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40551, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40592, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40626, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40663, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40732, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40808, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09191 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-973385) 67108864, #[(⟨6, 1789, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44027, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114043, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114045, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09196, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v17869, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove140), (EN.Certificate.SharedKeys.v19763, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove141), (EN.Certificate.SharedKeys.v19805, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove142), (EN.Certificate.SharedKeys.v21043, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (EN.Certificate.SharedKeys.v23024, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove144), (EN.Certificate.SharedKeys.v27122, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (EN.Certificate.SharedKeys.v27200, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove146), (EN.Certificate.SharedKeys.v31188, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v23024, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove148), (EN.Certificate.SharedKeys.v27122, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (EN.Certificate.SharedKeys.v27200, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove150), (EN.Certificate.SharedKeys.v31188, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v30599, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (EN.Certificate.SharedKeys.v36912, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v36967, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove154), (EN.Certificate.SharedKeys.v38068, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v34800, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove156), (EN.Certificate.SharedKeys.v35294, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (EN.Certificate.SharedKeys.v35345, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (EN.Certificate.SharedKeys.v36035, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v38547, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (EN.Certificate.SharedKeys.v39361, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v39530, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40112, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v38547, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (EN.Certificate.SharedKeys.v39361, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v39530, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40112, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40422, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40593, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40664, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40809, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09191 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-181975) 33554432, #[(⟨6, 1789, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44027, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61111, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114043, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114170, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114554, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09195, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v18891, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove172), (EN.Certificate.SharedKeys.v19763, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove141), (EN.Certificate.SharedKeys.v20955, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove173), (EN.Certificate.SharedKeys.v21043, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (EN.Certificate.SharedKeys.v26655, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove174), (EN.Certificate.SharedKeys.v27122, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (EN.Certificate.SharedKeys.v31020, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (EN.Certificate.SharedKeys.v31188, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v26655, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove176), (EN.Certificate.SharedKeys.v27122, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (EN.Certificate.SharedKeys.v31020, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (EN.Certificate.SharedKeys.v31188, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v35653, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (EN.Certificate.SharedKeys.v36912, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v38029, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38068, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v34965, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove180), (EN.Certificate.SharedKeys.v35294, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (EN.Certificate.SharedKeys.v35910, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (EN.Certificate.SharedKeys.v36035, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v39270, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (EN.Certificate.SharedKeys.v39361, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v40007, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40112, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v39270, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (EN.Certificate.SharedKeys.v39361, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v40007, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40112, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40552, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40593, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40733, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40809, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09191 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-636819) 67108864, #[(⟨6, 1789, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7150, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111598, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114045, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114170, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114556, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09194, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v19337, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove188), (EN.Certificate.SharedKeys.v19805, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove142), (EN.Certificate.SharedKeys.v20955, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove173), (EN.Certificate.SharedKeys.v21043, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (EN.Certificate.SharedKeys.v26852, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove189), (EN.Certificate.SharedKeys.v27200, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove146), (EN.Certificate.SharedKeys.v31020, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (EN.Certificate.SharedKeys.v31188, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v26852, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove190), (EN.Certificate.SharedKeys.v27200, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove150), (EN.Certificate.SharedKeys.v31020, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (EN.Certificate.SharedKeys.v31188, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v36876, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (EN.Certificate.SharedKeys.v36967, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove154), (EN.Certificate.SharedKeys.v38029, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38068, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v35195, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove192), (EN.Certificate.SharedKeys.v35345, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (EN.Certificate.SharedKeys.v35910, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (EN.Certificate.SharedKeys.v36035, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v39439, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (EN.Certificate.SharedKeys.v39530, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40007, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40112, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v39439, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (EN.Certificate.SharedKeys.v39530, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40007, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40112, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40627, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40664, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40733, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40809, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09191 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (36657) 16777216, #[(⟨6, 1789, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39659, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09193, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove196), (EN.Certificate.SharedKeys.v22555, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove197), (EN.Certificate.SharedKeys.v23024, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove144), (EN.Certificate.SharedKeys.v26655, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove174), (EN.Certificate.SharedKeys.v27122, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (EN.Certificate.SharedKeys.v26852, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove189), (EN.Certificate.SharedKeys.v27200, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove146), (EN.Certificate.SharedKeys.v31020, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (EN.Certificate.SharedKeys.v31188, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v28952, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove198), (EN.Certificate.SharedKeys.v30599, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (EN.Certificate.SharedKeys.v35653, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (EN.Certificate.SharedKeys.v36912, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v36876, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (EN.Certificate.SharedKeys.v36967, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove154), (EN.Certificate.SharedKeys.v38029, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38068, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v38497, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove199), (EN.Certificate.SharedKeys.v38547, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (EN.Certificate.SharedKeys.v39270, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (EN.Certificate.SharedKeys.v39361, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v39439, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (EN.Certificate.SharedKeys.v39530, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40007, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40112, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v40367, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (EN.Certificate.SharedKeys.v40422, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40552, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40593, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40627, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40664, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40733, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40809, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (36657) 16777216, #[(⟨6, 1789, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39659, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09191 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-940405) 33554432, #[(⟨6, 1789, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58997, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113979, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114042, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114043, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114044, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114045, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114170, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114490, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09192, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v34717, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove201), (EN.Certificate.SharedKeys.v34800, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove156), (EN.Certificate.SharedKeys.v34965, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove180), (EN.Certificate.SharedKeys.v35294, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (EN.Certificate.SharedKeys.v35195, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove192), (EN.Certificate.SharedKeys.v35345, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (EN.Certificate.SharedKeys.v35910, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (EN.Certificate.SharedKeys.v36035, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v38497, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove199), (EN.Certificate.SharedKeys.v38547, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (EN.Certificate.SharedKeys.v39270, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (EN.Certificate.SharedKeys.v39361, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v39439, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (EN.Certificate.SharedKeys.v39530, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40007, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40112, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v38497, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove202), (EN.Certificate.SharedKeys.v38547, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (EN.Certificate.SharedKeys.v39270, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (EN.Certificate.SharedKeys.v39361, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v39439, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (EN.Certificate.SharedKeys.v39530, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40007, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40112, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40367, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (EN.Certificate.SharedKeys.v40422, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40552, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40593, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40627, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40664, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40733, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40809, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03540 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-585487) 67108864, #[(⟨5, 495, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 495, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 1789, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7166, 9, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15870, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15871, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03542, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v09202, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove132), (EN.Certificate.SharedKeys.v11266, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove125), (EN.Certificate.SharedKeys.v11504, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove110), (EN.Certificate.SharedKeys.v11839, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove111), (EN.Certificate.SharedKeys.v13707, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove133), (EN.Certificate.SharedKeys.v14897, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove127), (EN.Certificate.SharedKeys.v15157, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove114), (EN.Certificate.SharedKeys.v15518, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v13707, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove134), (EN.Certificate.SharedKeys.v14897, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove129), (EN.Certificate.SharedKeys.v15157, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove118), (EN.Certificate.SharedKeys.v15518, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove119), (EN.Certificate.SharedKeys.v15247, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove135), (EN.Certificate.SharedKeys.v15579, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15804, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove122), (EN.Certificate.SharedKeys.v15840, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03540 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-463391) 33554432, #[(⟨5, 495, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 495, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 1759, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7103, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8159, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 4063, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03546, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v08487, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove124), (EN.Certificate.SharedKeys.v11265, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove109), (EN.Certificate.SharedKeys.v11266, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove125), (EN.Certificate.SharedKeys.v11839, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove111), (EN.Certificate.SharedKeys.v11349, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove126), (EN.Certificate.SharedKeys.v14895, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove113), (EN.Certificate.SharedKeys.v14897, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove127), (EN.Certificate.SharedKeys.v15518, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v11349, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove128), (EN.Certificate.SharedKeys.v14895, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove117), (EN.Certificate.SharedKeys.v14897, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove129), (EN.Certificate.SharedKeys.v15518, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove119), (EN.Certificate.SharedKeys.v11866, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove130), (EN.Certificate.SharedKeys.v15577, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (EN.Certificate.SharedKeys.v15579, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15840, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03540 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-363417) 67108864, #[(⟨5, 495, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 495, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 1789, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7166, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8159, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7166, 9, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15870, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03543, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v09200, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove108), (EN.Certificate.SharedKeys.v11265, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove109), (EN.Certificate.SharedKeys.v11504, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove110), (EN.Certificate.SharedKeys.v11839, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove111), (EN.Certificate.SharedKeys.v13704, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove112), (EN.Certificate.SharedKeys.v14895, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove113), (EN.Certificate.SharedKeys.v15157, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove114), (EN.Certificate.SharedKeys.v15518, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v13704, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove116), (EN.Certificate.SharedKeys.v14895, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove117), (EN.Certificate.SharedKeys.v15157, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove118), (EN.Certificate.SharedKeys.v15518, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove119), (EN.Certificate.SharedKeys.v15245, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove120), (EN.Certificate.SharedKeys.v15577, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (EN.Certificate.SharedKeys.v15804, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove122), (EN.Certificate.SharedKeys.v15840, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03540 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-142037) 16777216, #[(⟨5, 495, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 495, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1789, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 9, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 9, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15870, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03541, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove136), (EN.Certificate.SharedKeys.v09327, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove137), (EN.Certificate.SharedKeys.v11349, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove126), (EN.Certificate.SharedKeys.v13704, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove112), (EN.Certificate.SharedKeys.v14895, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove113), (EN.Certificate.SharedKeys.v13707, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove133), (EN.Certificate.SharedKeys.v14897, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove127), (EN.Certificate.SharedKeys.v15157, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove114), (EN.Certificate.SharedKeys.v15518, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v11603, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove138), (EN.Certificate.SharedKeys.v11866, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove130), (EN.Certificate.SharedKeys.v15245, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove120), (EN.Certificate.SharedKeys.v15577, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (EN.Certificate.SharedKeys.v15247, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove135), (EN.Certificate.SharedKeys.v15579, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15804, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove122), (EN.Certificate.SharedKeys.v15840, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-142037) 16777216, #[(⟨5, 495, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 495, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1789, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 9, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 9, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15870, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09197 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-611511) 67108864, #[(⟨6, 1789, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44027, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114043, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114045, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09202, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v17870, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove140), (EN.Certificate.SharedKeys.v19764, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove141), (EN.Certificate.SharedKeys.v19806, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove142), (EN.Certificate.SharedKeys.v21044, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (EN.Certificate.SharedKeys.v23028, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove144), (EN.Certificate.SharedKeys.v27124, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (EN.Certificate.SharedKeys.v27201, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove146), (EN.Certificate.SharedKeys.v31189, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v23028, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove148), (EN.Certificate.SharedKeys.v27124, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (EN.Certificate.SharedKeys.v27201, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove150), (EN.Certificate.SharedKeys.v31189, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v30603, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (EN.Certificate.SharedKeys.v36915, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v36968, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove154), (EN.Certificate.SharedKeys.v38070, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v34802, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove156), (EN.Certificate.SharedKeys.v35296, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (EN.Certificate.SharedKeys.v35347, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (EN.Certificate.SharedKeys.v36037, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v38550, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (EN.Certificate.SharedKeys.v39365, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v39534, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40117, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v38550, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (EN.Certificate.SharedKeys.v39365, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v39534, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40117, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40425, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40597, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40668, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40810, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09197 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-156231) 33554432, #[(⟨6, 1789, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44027, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61111, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114043, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114170, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114554, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09201, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v18887, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove172), (EN.Certificate.SharedKeys.v19764, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove141), (EN.Certificate.SharedKeys.v20956, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove173), (EN.Certificate.SharedKeys.v21044, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (EN.Certificate.SharedKeys.v26657, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove174), (EN.Certificate.SharedKeys.v27124, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (EN.Certificate.SharedKeys.v31021, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (EN.Certificate.SharedKeys.v31189, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v26657, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove176), (EN.Certificate.SharedKeys.v27124, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (EN.Certificate.SharedKeys.v31021, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (EN.Certificate.SharedKeys.v31189, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v35650, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (EN.Certificate.SharedKeys.v36915, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v38030, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38070, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v34962, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove180), (EN.Certificate.SharedKeys.v35296, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (EN.Certificate.SharedKeys.v35912, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (EN.Certificate.SharedKeys.v36037, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v39274, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (EN.Certificate.SharedKeys.v39365, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v40012, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40117, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v39274, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (EN.Certificate.SharedKeys.v39365, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v40012, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40117, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40556, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40597, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40734, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40810, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11168
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11184

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09197 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (482589) 67108864, #[(⟨6, 1789, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7150, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111598, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114045, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114170, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114556, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09200, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v19338, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove188), (EN.Certificate.SharedKeys.v19806, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove142), (EN.Certificate.SharedKeys.v20956, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove173), (EN.Certificate.SharedKeys.v21044, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (EN.Certificate.SharedKeys.v26854, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove189), (EN.Certificate.SharedKeys.v27201, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove146), (EN.Certificate.SharedKeys.v31021, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (EN.Certificate.SharedKeys.v31189, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v26854, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove190), (EN.Certificate.SharedKeys.v27201, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove150), (EN.Certificate.SharedKeys.v31021, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (EN.Certificate.SharedKeys.v31189, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v36878, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (EN.Certificate.SharedKeys.v36968, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove154), (EN.Certificate.SharedKeys.v38030, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38070, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v35197, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove192), (EN.Certificate.SharedKeys.v35347, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (EN.Certificate.SharedKeys.v35912, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (EN.Certificate.SharedKeys.v36037, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v39443, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (EN.Certificate.SharedKeys.v39534, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40012, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40117, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v39443, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (EN.Certificate.SharedKeys.v39534, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40012, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40117, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40631, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40668, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40734, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40810, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09197 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (69069) 33554432, #[(⟨6, 1789, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39659, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09199, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove196), (EN.Certificate.SharedKeys.v22559, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove197), (EN.Certificate.SharedKeys.v23028, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove144), (EN.Certificate.SharedKeys.v26657, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove174), (EN.Certificate.SharedKeys.v27124, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (EN.Certificate.SharedKeys.v26854, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove189), (EN.Certificate.SharedKeys.v27201, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove146), (EN.Certificate.SharedKeys.v31021, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (EN.Certificate.SharedKeys.v31189, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v28953, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove198), (EN.Certificate.SharedKeys.v30603, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (EN.Certificate.SharedKeys.v35650, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (EN.Certificate.SharedKeys.v36915, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v36878, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (EN.Certificate.SharedKeys.v36968, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove154), (EN.Certificate.SharedKeys.v38030, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38070, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v38500, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove199), (EN.Certificate.SharedKeys.v38550, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (EN.Certificate.SharedKeys.v39274, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (EN.Certificate.SharedKeys.v39365, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v39443, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (EN.Certificate.SharedKeys.v39534, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40012, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40117, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v40370, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (EN.Certificate.SharedKeys.v40425, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40556, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40597, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40631, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40668, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40734, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40810, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (69069) 33554432, #[(⟨6, 1789, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39659, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09197 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-253) 16384, #[(⟨6, 1789, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58997, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113979, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114042, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114043, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114044, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114045, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114170, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114490, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09198, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v34719, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove201), (EN.Certificate.SharedKeys.v34802, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove156), (EN.Certificate.SharedKeys.v34962, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove180), (EN.Certificate.SharedKeys.v35296, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (EN.Certificate.SharedKeys.v35197, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove192), (EN.Certificate.SharedKeys.v35347, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (EN.Certificate.SharedKeys.v35912, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (EN.Certificate.SharedKeys.v36037, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v38500, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove199), (EN.Certificate.SharedKeys.v38550, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (EN.Certificate.SharedKeys.v39274, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (EN.Certificate.SharedKeys.v39365, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v39443, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (EN.Certificate.SharedKeys.v39534, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40012, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40117, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v38500, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove202), (EN.Certificate.SharedKeys.v38550, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (EN.Certificate.SharedKeys.v39274, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (EN.Certificate.SharedKeys.v39365, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v39443, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (EN.Certificate.SharedKeys.v39534, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40012, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40117, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40370, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (EN.Certificate.SharedKeys.v40425, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40556, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40597, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40631, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40668, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40734, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40810, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03551 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-187785) 8388608, #[(⟨5, 495, 0, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 495, 0, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 1789, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15870, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03553, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v09209, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove137), (EN.Certificate.SharedKeys.v11273, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove126), (EN.Certificate.SharedKeys.v13686, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove112), (EN.Certificate.SharedKeys.v14890, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove113), (EN.Certificate.SharedKeys.v13714, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove205), (EN.Certificate.SharedKeys.v14904, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove210), (EN.Certificate.SharedKeys.v15179, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove114), (EN.Certificate.SharedKeys.v15523, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v11524, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove138), (EN.Certificate.SharedKeys.v11845, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove130), (EN.Certificate.SharedKeys.v15182, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove120), (EN.Certificate.SharedKeys.v15525, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (EN.Certificate.SharedKeys.v15189, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove135), (EN.Certificate.SharedKeys.v15531, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15809, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove122), (EN.Certificate.SharedKeys.v15845, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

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
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03551 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-385905) 67108864, #[(⟨5, 495, 0, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 495, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1759, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03559, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v08492, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove124), (EN.Certificate.SharedKeys.v11271, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove109), (EN.Certificate.SharedKeys.v11310, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove125), (EN.Certificate.SharedKeys.v11843, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove111), (EN.Certificate.SharedKeys.v11273, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove126), (EN.Certificate.SharedKeys.v14890, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove113), (EN.Certificate.SharedKeys.v14904, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove210), (EN.Certificate.SharedKeys.v15523, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v11311, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove128), (EN.Certificate.SharedKeys.v14901, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove117), (EN.Certificate.SharedKeys.v14964, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove129), (EN.Certificate.SharedKeys.v15528, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove119), (EN.Certificate.SharedKeys.v11845, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove130), (EN.Certificate.SharedKeys.v15525, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (EN.Certificate.SharedKeys.v15531, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15845, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03551 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-72505) 4194304, #[(⟨5, 495, 0, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 495, 0, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1789, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15870, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03552, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v09308, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove207), (EN.Certificate.SharedKeys.v11311, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove128), (EN.Certificate.SharedKeys.v13710, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove116), (EN.Certificate.SharedKeys.v14901, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove117), (EN.Certificate.SharedKeys.v13811, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove134), (EN.Certificate.SharedKeys.v14964, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove129), (EN.Certificate.SharedKeys.v15184, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove118), (EN.Certificate.SharedKeys.v15528, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove119), (EN.Certificate.SharedKeys.v11524, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove138), (EN.Certificate.SharedKeys.v11845, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove130), (EN.Certificate.SharedKeys.v15182, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove120), (EN.Certificate.SharedKeys.v15525, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (EN.Certificate.SharedKeys.v15189, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove135), (EN.Certificate.SharedKeys.v15531, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15809, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove122), (EN.Certificate.SharedKeys.v15845, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03551 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-875493) 67108864, #[(⟨5, 495, 0, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 495, 0, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1789, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15870, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03556, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v09206, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove108), (EN.Certificate.SharedKeys.v11271, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove109), (EN.Certificate.SharedKeys.v11521, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove110), (EN.Certificate.SharedKeys.v11843, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove111), (EN.Certificate.SharedKeys.v13686, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove112), (EN.Certificate.SharedKeys.v14890, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove113), (EN.Certificate.SharedKeys.v15179, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove114), (EN.Certificate.SharedKeys.v15523, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v13710, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove116), (EN.Certificate.SharedKeys.v14901, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove117), (EN.Certificate.SharedKeys.v15184, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove118), (EN.Certificate.SharedKeys.v15528, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove119), (EN.Certificate.SharedKeys.v15182, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove120), (EN.Certificate.SharedKeys.v15525, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (EN.Certificate.SharedKeys.v15809, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove122), (EN.Certificate.SharedKeys.v15845, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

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
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03551 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-410671) 33554432, #[(⟨5, 495, 0, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 495, 0, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1789, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15870, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03555, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v09307, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove132), (EN.Certificate.SharedKeys.v11310, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove125), (EN.Certificate.SharedKeys.v11521, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove110), (EN.Certificate.SharedKeys.v11843, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove111), (EN.Certificate.SharedKeys.v13714, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove205), (EN.Certificate.SharedKeys.v14904, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove210), (EN.Certificate.SharedKeys.v15179, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove114), (EN.Certificate.SharedKeys.v15523, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v13811, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove134), (EN.Certificate.SharedKeys.v14964, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove129), (EN.Certificate.SharedKeys.v15184, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove118), (EN.Certificate.SharedKeys.v15528, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove119), (EN.Certificate.SharedKeys.v15189, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove135), (EN.Certificate.SharedKeys.v15531, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15809, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove122), (EN.Certificate.SharedKeys.v15845, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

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
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09203 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-248073) 67108864, #[(⟨6, 1789, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09209, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v17871, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove140), (EN.Certificate.SharedKeys.v19765, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove141), (EN.Certificate.SharedKeys.v19809, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove142), (EN.Certificate.SharedKeys.v21045, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (EN.Certificate.SharedKeys.v23025, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove144), (EN.Certificate.SharedKeys.v27123, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (EN.Certificate.SharedKeys.v27205, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove146), (EN.Certificate.SharedKeys.v31190, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v23029, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove148), (EN.Certificate.SharedKeys.v27125, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (EN.Certificate.SharedKeys.v27206, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove150), (EN.Certificate.SharedKeys.v31191, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v30600, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (EN.Certificate.SharedKeys.v36913, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v36971, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove154), (EN.Certificate.SharedKeys.v38071, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v34803, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove156), (EN.Certificate.SharedKeys.v35298, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (EN.Certificate.SharedKeys.v35350, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (EN.Certificate.SharedKeys.v36039, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v38551, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (EN.Certificate.SharedKeys.v39366, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v39537, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40118, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v38552, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (EN.Certificate.SharedKeys.v39367, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v39538, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40119, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40426, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40598, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40670, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40811, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09203 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (116943) 33554432, #[(⟨6, 1789, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09208, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v18888, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove172), (EN.Certificate.SharedKeys.v19765, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove141), (EN.Certificate.SharedKeys.v20957, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove173), (EN.Certificate.SharedKeys.v21045, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (EN.Certificate.SharedKeys.v26656, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove174), (EN.Certificate.SharedKeys.v27123, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (EN.Certificate.SharedKeys.v31022, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (EN.Certificate.SharedKeys.v31190, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v26658, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove176), (EN.Certificate.SharedKeys.v27125, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (EN.Certificate.SharedKeys.v31024, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (EN.Certificate.SharedKeys.v31191, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v35642, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (EN.Certificate.SharedKeys.v36913, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v38031, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38071, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v34964, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove180), (EN.Certificate.SharedKeys.v35298, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (EN.Certificate.SharedKeys.v35914, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (EN.Certificate.SharedKeys.v36039, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v39275, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (EN.Certificate.SharedKeys.v39366, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v40013, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40118, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v39276, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (EN.Certificate.SharedKeys.v39367, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v40014, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40119, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40557, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40598, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40735, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40811, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09203 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (21639) 33554432, #[(⟨6, 1789, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7150, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09207, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v19341, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove188), (EN.Certificate.SharedKeys.v19809, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove142), (EN.Certificate.SharedKeys.v20957, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove173), (EN.Certificate.SharedKeys.v21045, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (EN.Certificate.SharedKeys.v26857, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove189), (EN.Certificate.SharedKeys.v27205, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove146), (EN.Certificate.SharedKeys.v31022, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (EN.Certificate.SharedKeys.v31190, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v26859, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove190), (EN.Certificate.SharedKeys.v27206, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove150), (EN.Certificate.SharedKeys.v31024, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (EN.Certificate.SharedKeys.v31191, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v36880, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (EN.Certificate.SharedKeys.v36971, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove154), (EN.Certificate.SharedKeys.v38031, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38071, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v35200, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove192), (EN.Certificate.SharedKeys.v35350, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (EN.Certificate.SharedKeys.v35914, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (EN.Certificate.SharedKeys.v36039, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v39446, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (EN.Certificate.SharedKeys.v39537, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40013, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40118, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v39447, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (EN.Certificate.SharedKeys.v39538, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40014, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40119, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40633, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40670, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40735, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40811, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09203 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (334165) 67108864, #[(⟨6, 1789, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39659, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09206, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v22556, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove197), (EN.Certificate.SharedKeys.v23025, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove144), (EN.Certificate.SharedKeys.v26656, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove174), (EN.Certificate.SharedKeys.v27123, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (EN.Certificate.SharedKeys.v26857, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove189), (EN.Certificate.SharedKeys.v27205, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove146), (EN.Certificate.SharedKeys.v31022, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (EN.Certificate.SharedKeys.v31190, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v28936, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove198), (EN.Certificate.SharedKeys.v30600, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (EN.Certificate.SharedKeys.v35642, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (EN.Certificate.SharedKeys.v36913, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v36880, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (EN.Certificate.SharedKeys.v36971, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove154), (EN.Certificate.SharedKeys.v38031, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38071, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v38501, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove211), (EN.Certificate.SharedKeys.v38551, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (EN.Certificate.SharedKeys.v39275, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (EN.Certificate.SharedKeys.v39366, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v39446, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (EN.Certificate.SharedKeys.v39537, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40013, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40118, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v40371, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (EN.Certificate.SharedKeys.v40426, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40557, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40598, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40633, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40670, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40735, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40811, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09203 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (117) 16384, #[(⟨6, 1789, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39659, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09205, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v22560, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove209), (EN.Certificate.SharedKeys.v23029, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove148), (EN.Certificate.SharedKeys.v26658, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove176), (EN.Certificate.SharedKeys.v27125, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (EN.Certificate.SharedKeys.v26859, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove190), (EN.Certificate.SharedKeys.v27206, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove150), (EN.Certificate.SharedKeys.v31024, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (EN.Certificate.SharedKeys.v31191, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v28936, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove198), (EN.Certificate.SharedKeys.v30600, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (EN.Certificate.SharedKeys.v35642, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (EN.Certificate.SharedKeys.v36913, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v36880, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (EN.Certificate.SharedKeys.v36971, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove154), (EN.Certificate.SharedKeys.v38031, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38071, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v38502, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove202), (EN.Certificate.SharedKeys.v38552, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (EN.Certificate.SharedKeys.v39276, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (EN.Certificate.SharedKeys.v39367, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v39447, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (EN.Certificate.SharedKeys.v39538, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40014, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40119, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40371, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (EN.Certificate.SharedKeys.v40426, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40557, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40598, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40633, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40670, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40735, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40811, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09203 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (597905) 67108864, #[(⟨6, 1789, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58997, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09204, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v34720, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove201), (EN.Certificate.SharedKeys.v34803, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove156), (EN.Certificate.SharedKeys.v34964, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove180), (EN.Certificate.SharedKeys.v35298, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (EN.Certificate.SharedKeys.v35200, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove192), (EN.Certificate.SharedKeys.v35350, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (EN.Certificate.SharedKeys.v35914, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (EN.Certificate.SharedKeys.v36039, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v38501, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove211), (EN.Certificate.SharedKeys.v38551, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (EN.Certificate.SharedKeys.v39275, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (EN.Certificate.SharedKeys.v39366, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v39446, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (EN.Certificate.SharedKeys.v39537, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40013, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40118, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v38502, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove202), (EN.Certificate.SharedKeys.v38552, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (EN.Certificate.SharedKeys.v39276, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (EN.Certificate.SharedKeys.v39367, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v39447, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (EN.Certificate.SharedKeys.v39538, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40014, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40119, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40371, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (EN.Certificate.SharedKeys.v40426, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40557, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40598, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40633, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40670, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40735, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40811, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03592 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3444311) 67108864, #[(⟨5, 495, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15870, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03596, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v09216, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove108), (EN.Certificate.SharedKeys.v11299, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove109), (EN.Certificate.SharedKeys.v11511, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove110), (EN.Certificate.SharedKeys.v11857, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove111), (EN.Certificate.SharedKeys.v13693, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove112), (EN.Certificate.SharedKeys.v14939, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove113), (EN.Certificate.SharedKeys.v15161, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove212), (EN.Certificate.SharedKeys.v15551, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v13721, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove116), (EN.Certificate.SharedKeys.v14953, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove117), (EN.Certificate.SharedKeys.v15175, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove118), (EN.Certificate.SharedKeys.v15557, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove119), (EN.Certificate.SharedKeys.v15223, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove203), (EN.Certificate.SharedKeys.v15599, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (EN.Certificate.SharedKeys.v15818, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove213), (EN.Certificate.SharedKeys.v15872, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11184
end
