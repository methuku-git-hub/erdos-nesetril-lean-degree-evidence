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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows10944
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P007
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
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

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows11072

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09130 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1719747) 67108864, #[(⟨6, 1788, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7086, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59126, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114490, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09133, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove189), (EN.Certificate.SharedKeys.v18863, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove190), (EN.Certificate.SharedKeys.v19743, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove158), (EN.Certificate.SharedKeys.v20939, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove191), (EN.Certificate.SharedKeys.v21033, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove160), (EN.Certificate.SharedKeys.v26618, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove192), (EN.Certificate.SharedKeys.v27084, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v30991, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove193), (EN.Certificate.SharedKeys.v31166, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v26618, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove194), (EN.Certificate.SharedKeys.v27084, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove166), (EN.Certificate.SharedKeys.v30991, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove195), (EN.Certificate.SharedKeys.v31166, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v35161, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove196), (EN.Certificate.SharedKeys.v36885, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v38017, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38046, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v34930, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove198), (EN.Certificate.SharedKeys.v35260, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v35883, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove199), (EN.Certificate.SharedKeys.v36007, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v39148, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39226, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39913, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39974, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v39148, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove202), (EN.Certificate.SharedKeys.v39226, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39913, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v39974, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v40399, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40454, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40496, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40542, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1719747) 67108864, #[(⟨6, 1788, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7086, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59126, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114490, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09130 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-91671) 4194304, #[(⟨6, 1788, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111598, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113656, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09132, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove221), (EN.Certificate.SharedKeys.v21953, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove206), (EN.Certificate.SharedKeys.v22940, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove161), (EN.Certificate.SharedKeys.v26618, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove192), (EN.Certificate.SharedKeys.v27084, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v26618, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove207), (EN.Certificate.SharedKeys.v27084, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove163), (EN.Certificate.SharedKeys.v30991, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove193), (EN.Certificate.SharedKeys.v31166, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v25331, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove208), (EN.Certificate.SharedKeys.v30473, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v35161, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove196), (EN.Certificate.SharedKeys.v36885, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v35161, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove209), (EN.Certificate.SharedKeys.v36885, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38017, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38046, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v32358, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove210), (EN.Certificate.SharedKeys.v38473, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39148, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39226, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39148, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove211), (EN.Certificate.SharedKeys.v39226, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39913, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39974, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v35472, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove212), (EN.Certificate.SharedKeys.v40357, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40399, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40454, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40399, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40454, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40496, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40542, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-91671) 4194304, #[(⟨6, 1788, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111598, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113656, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09130 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1173769) 67108864, #[(⟨6, 1788, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48048, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59132, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61176, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113977, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114040, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 114041, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 114168, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59324, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09131, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v30401, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove218), (EN.Certificate.SharedKeys.v34781, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove173), (EN.Certificate.SharedKeys.v34930, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove198), (EN.Certificate.SharedKeys.v35260, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v34930, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove219), (EN.Certificate.SharedKeys.v35260, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove175), (EN.Certificate.SharedKeys.v35883, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove199), (EN.Certificate.SharedKeys.v36007, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v32358, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove210), (EN.Certificate.SharedKeys.v38473, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39148, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39226, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39148, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove211), (EN.Certificate.SharedKeys.v39226, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39913, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39974, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v32358, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove216), (EN.Certificate.SharedKeys.v38473, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove181), (EN.Certificate.SharedKeys.v39148, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove202), (EN.Certificate.SharedKeys.v39226, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39148, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove217), (EN.Certificate.SharedKeys.v39226, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39913, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v39974, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v35472, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove212), (EN.Certificate.SharedKeys.v40357, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40399, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40454, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40399, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40454, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40496, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40542, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09135 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1215761) 67108864, #[(⟨6, 1788, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09141, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v17860, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove157), (EN.Certificate.SharedKeys.v19744, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove158), (EN.Certificate.SharedKeys.v19746, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove159), (EN.Certificate.SharedKeys.v21034, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove160), (EN.Certificate.SharedKeys.v22938, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove161), (EN.Certificate.SharedKeys.v27083, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v27087, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove163), (EN.Certificate.SharedKeys.v31167, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v22941, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove165), (EN.Certificate.SharedKeys.v27085, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove166), (EN.Certificate.SharedKeys.v27089, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove167), (EN.Certificate.SharedKeys.v31168, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v30471, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v36883, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v36887, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38047, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v34782, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove173), (EN.Certificate.SharedKeys.v35262, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v35263, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove175), (EN.Certificate.SharedKeys.v36009, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v38474, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39227, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39229, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39975, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v38475, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove181), (EN.Certificate.SharedKeys.v39228, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39230, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39976, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v40358, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40455, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40456, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40543, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09135 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-8711669) 67108864, #[(⟨6, 1788, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09140, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v18870, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove190), (EN.Certificate.SharedKeys.v19744, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove158), (EN.Certificate.SharedKeys.v20940, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove191), (EN.Certificate.SharedKeys.v21034, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove160), (EN.Certificate.SharedKeys.v26617, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove192), (EN.Certificate.SharedKeys.v27083, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v30992, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove193), (EN.Certificate.SharedKeys.v31167, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v26619, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove194), (EN.Certificate.SharedKeys.v27085, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove166), (EN.Certificate.SharedKeys.v30994, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove195), (EN.Certificate.SharedKeys.v31168, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v35145, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove196), (EN.Certificate.SharedKeys.v36883, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v38018, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38047, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v34942, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove198), (EN.Certificate.SharedKeys.v35262, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v35885, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove199), (EN.Certificate.SharedKeys.v36009, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v39149, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39227, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39914, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39975, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v39150, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove202), (EN.Certificate.SharedKeys.v39228, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39915, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v39976, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v40400, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40455, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40497, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40543, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09135 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2967651) 33554432, #[(⟨6, 1788, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7086, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09139, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v18883, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove229), (EN.Certificate.SharedKeys.v19746, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove159), (EN.Certificate.SharedKeys.v20940, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove191), (EN.Certificate.SharedKeys.v21034, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove160), (EN.Certificate.SharedKeys.v26621, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove207), (EN.Certificate.SharedKeys.v27087, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove163), (EN.Certificate.SharedKeys.v30992, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove193), (EN.Certificate.SharedKeys.v31167, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v26623, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove215), (EN.Certificate.SharedKeys.v27089, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove167), (EN.Certificate.SharedKeys.v30994, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove195), (EN.Certificate.SharedKeys.v31168, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v35158, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove209), (EN.Certificate.SharedKeys.v36887, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38018, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38047, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v34950, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove219), (EN.Certificate.SharedKeys.v35263, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove175), (EN.Certificate.SharedKeys.v35885, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove199), (EN.Certificate.SharedKeys.v36009, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v39151, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove211), (EN.Certificate.SharedKeys.v39229, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39914, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39975, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v39152, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove217), (EN.Certificate.SharedKeys.v39230, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39915, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v39976, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v40401, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40456, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40497, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40543, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09135 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-4398487) 33554432, #[(⟨6, 1788, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39533, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09138, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v21938, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove206), (EN.Certificate.SharedKeys.v22938, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove161), (EN.Certificate.SharedKeys.v26617, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove192), (EN.Certificate.SharedKeys.v27083, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v26621, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove207), (EN.Certificate.SharedKeys.v27087, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove163), (EN.Certificate.SharedKeys.v30992, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove193), (EN.Certificate.SharedKeys.v31167, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v25324, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove208), (EN.Certificate.SharedKeys.v30471, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v35145, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove196), (EN.Certificate.SharedKeys.v36883, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v35158, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove209), (EN.Certificate.SharedKeys.v36887, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38018, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38047, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v32335, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove210), (EN.Certificate.SharedKeys.v38474, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39149, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39227, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39151, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove211), (EN.Certificate.SharedKeys.v39229, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39914, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39975, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v35461, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove212), (EN.Certificate.SharedKeys.v40358, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40400, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40455, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40401, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40456, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40497, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40543, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09135 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3875963) 33554432, #[(⟨6, 1788, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09137, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v21952, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove214), (EN.Certificate.SharedKeys.v22941, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove165), (EN.Certificate.SharedKeys.v26619, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove194), (EN.Certificate.SharedKeys.v27085, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove166), (EN.Certificate.SharedKeys.v26623, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove215), (EN.Certificate.SharedKeys.v27089, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove167), (EN.Certificate.SharedKeys.v30994, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove195), (EN.Certificate.SharedKeys.v31168, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v25324, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove208), (EN.Certificate.SharedKeys.v30471, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v35145, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove196), (EN.Certificate.SharedKeys.v36883, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v35158, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove209), (EN.Certificate.SharedKeys.v36887, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38018, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38047, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v32356, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove216), (EN.Certificate.SharedKeys.v38475, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove181), (EN.Certificate.SharedKeys.v39150, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove202), (EN.Certificate.SharedKeys.v39228, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39152, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove217), (EN.Certificate.SharedKeys.v39230, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39915, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v39976, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v35461, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove212), (EN.Certificate.SharedKeys.v40358, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40400, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40455, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40401, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40456, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40497, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40543, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09135 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-14232489) 67108864, #[(⟨6, 1788, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48048, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09136, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v30399, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove218), (EN.Certificate.SharedKeys.v34782, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove173), (EN.Certificate.SharedKeys.v34942, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove198), (EN.Certificate.SharedKeys.v35262, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v34950, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove219), (EN.Certificate.SharedKeys.v35263, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove175), (EN.Certificate.SharedKeys.v35885, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove199), (EN.Certificate.SharedKeys.v36009, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v32335, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove210), (EN.Certificate.SharedKeys.v38474, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39149, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39227, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39151, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove211), (EN.Certificate.SharedKeys.v39229, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39914, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39975, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v32356, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove216), (EN.Certificate.SharedKeys.v38475, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove181), (EN.Certificate.SharedKeys.v39150, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove202), (EN.Certificate.SharedKeys.v39228, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39152, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove217), (EN.Certificate.SharedKeys.v39230, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39915, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v39976, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v35461, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove212), (EN.Certificate.SharedKeys.v40358, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40400, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40455, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40401, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40456, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40497, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40543, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03263 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-238043) 16777216, #[(⟨5, 254, 7, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 7, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1788, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7101, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -4), (⟨6, 8157, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6654, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03264, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove124), (EN.Certificate.SharedKeys.v09146, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove125), (EN.Certificate.SharedKeys.v13028, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove126), (EN.Certificate.SharedKeys.v13028, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove127), (EN.Certificate.SharedKeys.v14534, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove237), (EN.Certificate.SharedKeys.v11080, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove129), (EN.Certificate.SharedKeys.v14784, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove238), (EN.Certificate.SharedKeys.v14784, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove222), (EN.Certificate.SharedKeys.v15252, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v11080, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove133), (EN.Certificate.SharedKeys.v14784, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove239), (EN.Certificate.SharedKeys.v14784, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove223), (EN.Certificate.SharedKeys.v15252, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove136), (EN.Certificate.SharedKeys.v11774, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove137), (EN.Certificate.SharedKeys.v15425, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove224), (EN.Certificate.SharedKeys.v15425, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove225), (EN.Certificate.SharedKeys.v15695, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03263 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-204889) 33554432, #[(⟨5, 254, 7, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 7, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7101, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8157, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2046, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03266, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove141), (EN.Certificate.SharedKeys.v08394, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove142), (EN.Certificate.SharedKeys.v10658, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove143), (EN.Certificate.SharedKeys.v10658, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove144), (EN.Certificate.SharedKeys.v11596, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove145), (EN.Certificate.SharedKeys.v10974, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove146), (EN.Certificate.SharedKeys.v14026, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove147), (EN.Certificate.SharedKeys.v14026, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove148), (EN.Certificate.SharedKeys.v14390, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove149), (EN.Certificate.SharedKeys.v11080, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove129), (EN.Certificate.SharedKeys.v14784, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove238), (EN.Certificate.SharedKeys.v14784, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove222), (EN.Certificate.SharedKeys.v15252, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v11774, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove137), (EN.Certificate.SharedKeys.v15425, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove224), (EN.Certificate.SharedKeys.v15425, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove225), (EN.Certificate.SharedKeys.v15695, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-204889) 33554432, #[(⟨5, 254, 7, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 7, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7101, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8157, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2046, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03263 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (12179) 67108864, #[(⟨5, 254, 7, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 7, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 766, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7101, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6142, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03270, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove220), (EN.Certificate.SharedKeys.v06807, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove150), (EN.Certificate.SharedKeys.v08134, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove240), (EN.Certificate.SharedKeys.v10658, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove143), (EN.Certificate.SharedKeys.v11596, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove145), (EN.Certificate.SharedKeys.v10658, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove152), (EN.Certificate.SharedKeys.v11596, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove153), (EN.Certificate.SharedKeys.v14026, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove147), (EN.Certificate.SharedKeys.v14390, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove149), (EN.Certificate.SharedKeys.v13028, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove126), (EN.Certificate.SharedKeys.v14534, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove237), (EN.Certificate.SharedKeys.v14784, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove238), (EN.Certificate.SharedKeys.v15252, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v14784, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove239), (EN.Certificate.SharedKeys.v15252, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove136), (EN.Certificate.SharedKeys.v15425, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove224), (EN.Certificate.SharedKeys.v15695, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (12179) 67108864, #[(⟨5, 254, 7, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 7, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 766, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7101, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6142, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows11072
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11088

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09142 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-224673) 33554432, #[(⟨6, 1788, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15356, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48124, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48051, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113657, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61180, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 114169, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114489, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114495, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09146, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v17861, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove157), (EN.Certificate.SharedKeys.v19747, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove158), (EN.Certificate.SharedKeys.v19747, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove159), (EN.Certificate.SharedKeys.v21035, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove160), (EN.Certificate.SharedKeys.v22951, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove161), (EN.Certificate.SharedKeys.v27097, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v27097, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove163), (EN.Certificate.SharedKeys.v31170, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v22951, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove165), (EN.Certificate.SharedKeys.v27097, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove166), (EN.Certificate.SharedKeys.v27097, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove167), (EN.Certificate.SharedKeys.v31170, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v30484, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v36900, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v36900, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38059, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v34790, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove173), (EN.Certificate.SharedKeys.v35274, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v35274, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove175), (EN.Certificate.SharedKeys.v36018, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v38485, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39252, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39252, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39995, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v38485, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove181), (EN.Certificate.SharedKeys.v39252, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39252, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39995, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v40359, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40457, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40457, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40544, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09142 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-96385) 67108864, #[(⟨6, 1788, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7086, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59126, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114490, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09145, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove189), (EN.Certificate.SharedKeys.v18859, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove190), (EN.Certificate.SharedKeys.v19747, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove158), (EN.Certificate.SharedKeys.v20942, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove191), (EN.Certificate.SharedKeys.v21035, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove160), (EN.Certificate.SharedKeys.v26631, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove192), (EN.Certificate.SharedKeys.v27097, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v30996, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove193), (EN.Certificate.SharedKeys.v31170, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v26631, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove194), (EN.Certificate.SharedKeys.v27097, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove166), (EN.Certificate.SharedKeys.v30996, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove195), (EN.Certificate.SharedKeys.v31170, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v35159, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove196), (EN.Certificate.SharedKeys.v36900, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v38019, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38059, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v34927, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove198), (EN.Certificate.SharedKeys.v35274, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v35894, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove199), (EN.Certificate.SharedKeys.v36018, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v39174, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39252, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39934, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39995, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v39174, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove202), (EN.Certificate.SharedKeys.v39252, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39934, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v39995, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v40402, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40457, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40498, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40544, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-96385) 67108864, #[(⟨6, 1788, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7086, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59126, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114490, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09142 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (1737) 33554432, #[(⟨6, 1788, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111598, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113656, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09144, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove221), (EN.Certificate.SharedKeys.v21957, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove206), (EN.Certificate.SharedKeys.v22951, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove161), (EN.Certificate.SharedKeys.v26631, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove192), (EN.Certificate.SharedKeys.v27097, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v26631, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove207), (EN.Certificate.SharedKeys.v27097, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove163), (EN.Certificate.SharedKeys.v30996, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove193), (EN.Certificate.SharedKeys.v31170, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v25332, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove208), (EN.Certificate.SharedKeys.v30484, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v35159, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove196), (EN.Certificate.SharedKeys.v36900, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v35159, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove209), (EN.Certificate.SharedKeys.v36900, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38019, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38059, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v32369, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove210), (EN.Certificate.SharedKeys.v38485, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39174, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39252, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39174, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove211), (EN.Certificate.SharedKeys.v39252, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39934, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39995, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v35473, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove212), (EN.Certificate.SharedKeys.v40359, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40402, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40457, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40402, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40457, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40498, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40544, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (1737) 33554432, #[(⟨6, 1788, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111598, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113656, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09142 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (5943) 2097152, #[(⟨6, 1788, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48048, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59132, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61176, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113977, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114040, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 114041, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 114168, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59324, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09143, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v30416, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove218), (EN.Certificate.SharedKeys.v34790, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove173), (EN.Certificate.SharedKeys.v34927, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove198), (EN.Certificate.SharedKeys.v35274, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v34927, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove219), (EN.Certificate.SharedKeys.v35274, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove175), (EN.Certificate.SharedKeys.v35894, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove199), (EN.Certificate.SharedKeys.v36018, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v32369, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove210), (EN.Certificate.SharedKeys.v38485, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39174, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39252, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39174, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove211), (EN.Certificate.SharedKeys.v39252, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39934, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39995, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v32369, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove216), (EN.Certificate.SharedKeys.v38485, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove181), (EN.Certificate.SharedKeys.v39174, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove202), (EN.Certificate.SharedKeys.v39252, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39174, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove217), (EN.Certificate.SharedKeys.v39252, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39934, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v39995, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v35473, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove212), (EN.Certificate.SharedKeys.v40359, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40402, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40457, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40402, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40457, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40498, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40544, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03198 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-394851) 8388608, #[(⟨5, 254, 1, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 1, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1788, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03199, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove124), (EN.Certificate.SharedKeys.v09153, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove125), (EN.Certificate.SharedKeys.v12927, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove126), (EN.Certificate.SharedKeys.v13022, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove127), (EN.Certificate.SharedKeys.v14522, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove237), (EN.Certificate.SharedKeys.v11087, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove129), (EN.Certificate.SharedKeys.v14699, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove238), (EN.Certificate.SharedKeys.v14731, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove222), (EN.Certificate.SharedKeys.v15185, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v11113, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove133), (EN.Certificate.SharedKeys.v14798, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove239), (EN.Certificate.SharedKeys.v14823, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove223), (EN.Certificate.SharedKeys.v15234, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove227), (EN.Certificate.SharedKeys.v11779, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove137), (EN.Certificate.SharedKeys.v15431, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove224), (EN.Certificate.SharedKeys.v15437, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove225), (EN.Certificate.SharedKeys.v15671, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03198 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-690519) 67108864, #[(⟨5, 254, 1, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 1, 7, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1751, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03204, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove124), (EN.Certificate.SharedKeys.v08352, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove142), (EN.Certificate.SharedKeys.v10448, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove143), (EN.Certificate.SharedKeys.v10630, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove144), (EN.Certificate.SharedKeys.v11519, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove145), (EN.Certificate.SharedKeys.v10980, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove146), (EN.Certificate.SharedKeys.v13875, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove147), (EN.Certificate.SharedKeys.v13986, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove148), (EN.Certificate.SharedKeys.v14362, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove149), (EN.Certificate.SharedKeys.v11087, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove129), (EN.Certificate.SharedKeys.v14699, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove238), (EN.Certificate.SharedKeys.v14731, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove222), (EN.Certificate.SharedKeys.v15185, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v11779, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove137), (EN.Certificate.SharedKeys.v15431, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove224), (EN.Certificate.SharedKeys.v15437, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove225), (EN.Certificate.SharedKeys.v15671, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03198 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-86051) 8388608, #[(⟨5, 254, 1, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 1, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1751, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03201, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove124), (EN.Certificate.SharedKeys.v08406, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove228), (EN.Certificate.SharedKeys.v10504, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove152), (EN.Certificate.SharedKeys.v10672, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove155), (EN.Certificate.SharedKeys.v11564, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove153), (EN.Certificate.SharedKeys.v10980, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove146), (EN.Certificate.SharedKeys.v13875, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove147), (EN.Certificate.SharedKeys.v13986, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove148), (EN.Certificate.SharedKeys.v14362, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove149), (EN.Certificate.SharedKeys.v11113, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove133), (EN.Certificate.SharedKeys.v14798, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove239), (EN.Certificate.SharedKeys.v14823, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove223), (EN.Certificate.SharedKeys.v15234, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove227), (EN.Certificate.SharedKeys.v11779, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove137), (EN.Certificate.SharedKeys.v15431, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove224), (EN.Certificate.SharedKeys.v15437, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove225), (EN.Certificate.SharedKeys.v15671, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03198 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1054339) 67108864, #[(⟨5, 254, 1, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 1, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03213, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove124), (EN.Certificate.SharedKeys.v06705, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove150), (EN.Certificate.SharedKeys.v08102, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove240), (EN.Certificate.SharedKeys.v10448, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove143), (EN.Certificate.SharedKeys.v11519, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove145), (EN.Certificate.SharedKeys.v10504, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove152), (EN.Certificate.SharedKeys.v11564, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove153), (EN.Certificate.SharedKeys.v13875, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove147), (EN.Certificate.SharedKeys.v14362, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove149), (EN.Certificate.SharedKeys.v12927, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove126), (EN.Certificate.SharedKeys.v14522, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove237), (EN.Certificate.SharedKeys.v14699, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove238), (EN.Certificate.SharedKeys.v15185, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v14798, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove239), (EN.Certificate.SharedKeys.v15234, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove227), (EN.Certificate.SharedKeys.v15431, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove224), (EN.Certificate.SharedKeys.v15671, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03198 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3065307) 67108864, #[(⟨5, 254, 1, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 1, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 766, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03208, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove124), (EN.Certificate.SharedKeys.v06788, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove154), (EN.Certificate.SharedKeys.v08102, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove240), (EN.Certificate.SharedKeys.v10630, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove144), (EN.Certificate.SharedKeys.v11519, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove145), (EN.Certificate.SharedKeys.v10672, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove155), (EN.Certificate.SharedKeys.v11564, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove153), (EN.Certificate.SharedKeys.v13986, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove148), (EN.Certificate.SharedKeys.v14362, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove149), (EN.Certificate.SharedKeys.v13022, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove127), (EN.Certificate.SharedKeys.v14522, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove237), (EN.Certificate.SharedKeys.v14731, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove222), (EN.Certificate.SharedKeys.v15185, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v14823, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove223), (EN.Certificate.SharedKeys.v15234, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove227), (EN.Certificate.SharedKeys.v15437, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove225), (EN.Certificate.SharedKeys.v15671, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09147 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (250309) 33554432, #[(⟨6, 1788, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09153, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v17862, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove157), (EN.Certificate.SharedKeys.v19748, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove158), (EN.Certificate.SharedKeys.v19750, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove159), (EN.Certificate.SharedKeys.v21036, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove160), (EN.Certificate.SharedKeys.v22945, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove161), (EN.Certificate.SharedKeys.v27091, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v27100, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove163), (EN.Certificate.SharedKeys.v31171, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v22952, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove165), (EN.Certificate.SharedKeys.v27098, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove166), (EN.Certificate.SharedKeys.v27102, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove167), (EN.Certificate.SharedKeys.v31172, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v30480, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v36891, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v36902, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38060, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v34791, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove173), (EN.Certificate.SharedKeys.v35276, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v35277, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove175), (EN.Certificate.SharedKeys.v36020, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v38486, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39253, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39255, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39996, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v38487, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove181), (EN.Certificate.SharedKeys.v39254, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39256, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39997, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v40360, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40458, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40459, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40545, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09147 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-531619) 67108864, #[(⟨6, 1788, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09152, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v18860, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove190), (EN.Certificate.SharedKeys.v19748, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove158), (EN.Certificate.SharedKeys.v20943, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove191), (EN.Certificate.SharedKeys.v21036, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove160), (EN.Certificate.SharedKeys.v26625, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove192), (EN.Certificate.SharedKeys.v27091, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v30997, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove193), (EN.Certificate.SharedKeys.v31171, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v26632, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove194), (EN.Certificate.SharedKeys.v27098, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove166), (EN.Certificate.SharedKeys.v30999, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove195), (EN.Certificate.SharedKeys.v31172, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v35144, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove196), (EN.Certificate.SharedKeys.v36891, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v38021, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38060, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v34929, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove198), (EN.Certificate.SharedKeys.v35276, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v35896, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove199), (EN.Certificate.SharedKeys.v36020, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v39175, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39253, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39935, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39996, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v39176, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove202), (EN.Certificate.SharedKeys.v39254, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39936, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v39997, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v40403, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40458, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40499, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40545, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09147 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-830507) 33554432, #[(⟨6, 1788, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7086, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09151, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v18864, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove229), (EN.Certificate.SharedKeys.v19750, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove159), (EN.Certificate.SharedKeys.v20943, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove191), (EN.Certificate.SharedKeys.v21036, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove160), (EN.Certificate.SharedKeys.v26634, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove207), (EN.Certificate.SharedKeys.v27100, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove163), (EN.Certificate.SharedKeys.v30997, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove193), (EN.Certificate.SharedKeys.v31171, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v26636, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove215), (EN.Certificate.SharedKeys.v27102, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove167), (EN.Certificate.SharedKeys.v30999, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove195), (EN.Certificate.SharedKeys.v31172, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v35156, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove209), (EN.Certificate.SharedKeys.v36902, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38021, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38060, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v34932, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove219), (EN.Certificate.SharedKeys.v35277, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove175), (EN.Certificate.SharedKeys.v35896, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove199), (EN.Certificate.SharedKeys.v36020, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v39177, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove211), (EN.Certificate.SharedKeys.v39255, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39935, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39996, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v39178, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove217), (EN.Certificate.SharedKeys.v39256, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39936, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v39997, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v40404, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40459, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40499, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40545, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09147 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-46437) 67108864, #[(⟨6, 1788, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39533, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09150, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v21941, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove206), (EN.Certificate.SharedKeys.v22945, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove161), (EN.Certificate.SharedKeys.v26625, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove192), (EN.Certificate.SharedKeys.v27091, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v26634, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove207), (EN.Certificate.SharedKeys.v27100, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove163), (EN.Certificate.SharedKeys.v30997, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove193), (EN.Certificate.SharedKeys.v31171, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v25325, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove208), (EN.Certificate.SharedKeys.v30480, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v35144, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove196), (EN.Certificate.SharedKeys.v36891, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v35156, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove209), (EN.Certificate.SharedKeys.v36902, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38021, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38060, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v32340, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove210), (EN.Certificate.SharedKeys.v38486, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39175, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39253, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39177, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove211), (EN.Certificate.SharedKeys.v39255, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39935, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39996, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v35462, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove212), (EN.Certificate.SharedKeys.v40360, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40403, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40458, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40404, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40459, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40499, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40545, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09147 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-160451) 67108864, #[(⟨6, 1788, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09149, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v21956, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove214), (EN.Certificate.SharedKeys.v22952, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove165), (EN.Certificate.SharedKeys.v26632, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove194), (EN.Certificate.SharedKeys.v27098, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove166), (EN.Certificate.SharedKeys.v26636, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove215), (EN.Certificate.SharedKeys.v27102, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove167), (EN.Certificate.SharedKeys.v30999, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove195), (EN.Certificate.SharedKeys.v31172, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v25325, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove208), (EN.Certificate.SharedKeys.v30480, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v35144, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove196), (EN.Certificate.SharedKeys.v36891, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v35156, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove209), (EN.Certificate.SharedKeys.v36902, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38021, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38060, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v32366, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove216), (EN.Certificate.SharedKeys.v38487, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove181), (EN.Certificate.SharedKeys.v39176, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove202), (EN.Certificate.SharedKeys.v39254, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39178, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove217), (EN.Certificate.SharedKeys.v39256, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39936, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v39997, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v35462, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove212), (EN.Certificate.SharedKeys.v40360, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40403, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40458, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40404, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40459, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40499, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40545, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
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

end EN.Certificate.ReplayDegreeRows.Rows11088
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11104

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09147 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-184395) 33554432, #[(⟨6, 1788, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48048, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09148, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v30412, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove218), (EN.Certificate.SharedKeys.v34791, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove173), (EN.Certificate.SharedKeys.v34929, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove198), (EN.Certificate.SharedKeys.v35276, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v34932, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove219), (EN.Certificate.SharedKeys.v35277, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove175), (EN.Certificate.SharedKeys.v35896, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove199), (EN.Certificate.SharedKeys.v36020, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v32340, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove210), (EN.Certificate.SharedKeys.v38486, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39175, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39253, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39177, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove211), (EN.Certificate.SharedKeys.v39255, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39935, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39996, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v32366, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove216), (EN.Certificate.SharedKeys.v38487, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove181), (EN.Certificate.SharedKeys.v39176, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove202), (EN.Certificate.SharedKeys.v39254, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39178, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove217), (EN.Certificate.SharedKeys.v39256, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39936, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v39997, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v35462, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove212), (EN.Certificate.SharedKeys.v40360, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40403, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40458, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40404, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40459, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40499, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40545, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03090 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1690165) 67108864, #[(⟨5, 254, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1788, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03091, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove124), (EN.Certificate.SharedKeys.v09160, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove125), (EN.Certificate.SharedKeys.v12879, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove126), (EN.Certificate.SharedKeys.v13009, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove127), (EN.Certificate.SharedKeys.v14493, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove237), (EN.Certificate.SharedKeys.v11120, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove129), (EN.Certificate.SharedKeys.v14686, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove130), (EN.Certificate.SharedKeys.v14724, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove222), (EN.Certificate.SharedKeys.v15128, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v11248, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove133), (EN.Certificate.SharedKeys.v14829, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove134), (EN.Certificate.SharedKeys.v14872, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove135), (EN.Certificate.SharedKeys.v15198, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove227), (EN.Certificate.SharedKeys.v11790, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove137), (EN.Certificate.SharedKeys.v15455, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove138), (EN.Certificate.SharedKeys.v15488, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove225), (EN.Certificate.SharedKeys.v15633, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03090 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2918779) 67108864, #[(⟨5, 254, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03096, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove124), (EN.Certificate.SharedKeys.v08339, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove142), (EN.Certificate.SharedKeys.v10413, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove143), (EN.Certificate.SharedKeys.v10623, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove144), (EN.Certificate.SharedKeys.v11482, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove145), (EN.Certificate.SharedKeys.v10999, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove146), (EN.Certificate.SharedKeys.v13827, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove147), (EN.Certificate.SharedKeys.v13966, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove148), (EN.Certificate.SharedKeys.v14328, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove149), (EN.Certificate.SharedKeys.v11120, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove129), (EN.Certificate.SharedKeys.v14686, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove130), (EN.Certificate.SharedKeys.v14724, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove222), (EN.Certificate.SharedKeys.v15128, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v11790, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove137), (EN.Certificate.SharedKeys.v15455, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove138), (EN.Certificate.SharedKeys.v15488, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove225), (EN.Certificate.SharedKeys.v15633, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03090 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-748893) 67108864, #[(⟨5, 254, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 1, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1751, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03093, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove124), (EN.Certificate.SharedKeys.v08440, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove228), (EN.Certificate.SharedKeys.v10476, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove152), (EN.Certificate.SharedKeys.v10707, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove155), (EN.Certificate.SharedKeys.v11526, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove153), (EN.Certificate.SharedKeys.v10999, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove146), (EN.Certificate.SharedKeys.v13827, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove147), (EN.Certificate.SharedKeys.v13966, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove148), (EN.Certificate.SharedKeys.v14328, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove149), (EN.Certificate.SharedKeys.v11248, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove133), (EN.Certificate.SharedKeys.v14829, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove134), (EN.Certificate.SharedKeys.v14872, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove135), (EN.Certificate.SharedKeys.v15198, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove227), (EN.Certificate.SharedKeys.v11790, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove137), (EN.Certificate.SharedKeys.v15455, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove138), (EN.Certificate.SharedKeys.v15488, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove225), (EN.Certificate.SharedKeys.v15633, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03090 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-482877) 16777216, #[(⟨5, 254, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03105, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove124), (EN.Certificate.SharedKeys.v06657, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove150), (EN.Certificate.SharedKeys.v08068, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove240), (EN.Certificate.SharedKeys.v10413, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove143), (EN.Certificate.SharedKeys.v11482, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove145), (EN.Certificate.SharedKeys.v10476, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove152), (EN.Certificate.SharedKeys.v11526, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove153), (EN.Certificate.SharedKeys.v13827, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove147), (EN.Certificate.SharedKeys.v14328, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove149), (EN.Certificate.SharedKeys.v12879, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove126), (EN.Certificate.SharedKeys.v14493, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove237), (EN.Certificate.SharedKeys.v14686, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove130), (EN.Certificate.SharedKeys.v15128, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v14829, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove134), (EN.Certificate.SharedKeys.v15198, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove227), (EN.Certificate.SharedKeys.v15455, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove138), (EN.Certificate.SharedKeys.v15633, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03090 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-963379) 33554432, #[(⟨5, 254, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 766, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03100, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove124), (EN.Certificate.SharedKeys.v06768, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove154), (EN.Certificate.SharedKeys.v08068, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove240), (EN.Certificate.SharedKeys.v10623, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove144), (EN.Certificate.SharedKeys.v11482, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove145), (EN.Certificate.SharedKeys.v10707, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove155), (EN.Certificate.SharedKeys.v11526, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove153), (EN.Certificate.SharedKeys.v13966, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove148), (EN.Certificate.SharedKeys.v14328, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove149), (EN.Certificate.SharedKeys.v13009, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove127), (EN.Certificate.SharedKeys.v14493, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove237), (EN.Certificate.SharedKeys.v14724, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove222), (EN.Certificate.SharedKeys.v15128, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v14872, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove135), (EN.Certificate.SharedKeys.v15198, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove227), (EN.Certificate.SharedKeys.v15488, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove225), (EN.Certificate.SharedKeys.v15633, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09154 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2288811) 33554432, #[(⟨6, 1788, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09160, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v17863, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove157), (EN.Certificate.SharedKeys.v19751, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove158), (EN.Certificate.SharedKeys.v19758, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove159), (EN.Certificate.SharedKeys.v21037, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove160), (EN.Certificate.SharedKeys.v22942, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove161), (EN.Certificate.SharedKeys.v27090, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v27112, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove163), (EN.Certificate.SharedKeys.v31174, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v22953, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove165), (EN.Certificate.SharedKeys.v27103, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove166), (EN.Certificate.SharedKeys.v27117, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove167), (EN.Certificate.SharedKeys.v31181, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v30474, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v36888, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v36907, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38061, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v34793, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove173), (EN.Certificate.SharedKeys.v35283, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v35288, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove175), (EN.Certificate.SharedKeys.v36027, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v38488, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39257, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39264, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39998, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v38492, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove181), (EN.Certificate.SharedKeys.v39261, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39266, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v40002, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v40361, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40460, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40464, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40546, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09154 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1980615) 33554432, #[(⟨6, 1788, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09159, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v18865, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove190), (EN.Certificate.SharedKeys.v19751, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove158), (EN.Certificate.SharedKeys.v20945, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove191), (EN.Certificate.SharedKeys.v21037, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove160), (EN.Certificate.SharedKeys.v26624, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove192), (EN.Certificate.SharedKeys.v27090, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v31001, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove193), (EN.Certificate.SharedKeys.v31174, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v26637, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove194), (EN.Certificate.SharedKeys.v27103, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove166), (EN.Certificate.SharedKeys.v31013, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove195), (EN.Certificate.SharedKeys.v31181, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v35138, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove196), (EN.Certificate.SharedKeys.v36888, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v38023, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38061, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v34940, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove198), (EN.Certificate.SharedKeys.v35283, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v35903, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove199), (EN.Certificate.SharedKeys.v36027, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v39179, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39257, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39937, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39998, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v39183, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove202), (EN.Certificate.SharedKeys.v39261, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39941, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v40002, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v40405, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40460, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40500, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40546, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09154 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3237243) 67108864, #[(⟨6, 1788, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7086, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09158, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v18884, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove229), (EN.Certificate.SharedKeys.v19758, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove159), (EN.Certificate.SharedKeys.v20945, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove191), (EN.Certificate.SharedKeys.v21037, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove160), (EN.Certificate.SharedKeys.v26646, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove207), (EN.Certificate.SharedKeys.v27112, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove163), (EN.Certificate.SharedKeys.v31001, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove193), (EN.Certificate.SharedKeys.v31174, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v26651, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove215), (EN.Certificate.SharedKeys.v27117, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove167), (EN.Certificate.SharedKeys.v31013, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove195), (EN.Certificate.SharedKeys.v31181, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v35152, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove209), (EN.Certificate.SharedKeys.v36907, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38023, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38061, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v34957, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove219), (EN.Certificate.SharedKeys.v35288, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove175), (EN.Certificate.SharedKeys.v35903, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove199), (EN.Certificate.SharedKeys.v36027, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v39186, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove211), (EN.Certificate.SharedKeys.v39264, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39937, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39998, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v39188, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove217), (EN.Certificate.SharedKeys.v39266, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39941, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v40002, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v40409, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40464, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40500, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40546, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09154 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-738089) 67108864, #[(⟨6, 1788, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39533, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09157, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v21934, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove206), (EN.Certificate.SharedKeys.v22942, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove161), (EN.Certificate.SharedKeys.v26624, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove192), (EN.Certificate.SharedKeys.v27090, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v26646, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove207), (EN.Certificate.SharedKeys.v27112, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove163), (EN.Certificate.SharedKeys.v31001, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove193), (EN.Certificate.SharedKeys.v31174, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v25318, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove208), (EN.Certificate.SharedKeys.v30474, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v35138, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove196), (EN.Certificate.SharedKeys.v36888, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v35152, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove209), (EN.Certificate.SharedKeys.v36907, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38023, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38061, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v32331, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove210), (EN.Certificate.SharedKeys.v38488, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39179, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39257, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39186, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove211), (EN.Certificate.SharedKeys.v39264, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39937, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39998, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v35455, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove212), (EN.Certificate.SharedKeys.v40361, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40405, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40460, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40409, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40464, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40500, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40546, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09154 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1765383) 67108864, #[(⟨6, 1788, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09156, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v21954, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove214), (EN.Certificate.SharedKeys.v22953, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove165), (EN.Certificate.SharedKeys.v26637, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove194), (EN.Certificate.SharedKeys.v27103, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove166), (EN.Certificate.SharedKeys.v26651, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove215), (EN.Certificate.SharedKeys.v27117, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove167), (EN.Certificate.SharedKeys.v31013, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove195), (EN.Certificate.SharedKeys.v31181, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v25318, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove208), (EN.Certificate.SharedKeys.v30474, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v35138, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove196), (EN.Certificate.SharedKeys.v36888, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v35152, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove209), (EN.Certificate.SharedKeys.v36907, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38023, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38061, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v32363, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove216), (EN.Certificate.SharedKeys.v38492, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove181), (EN.Certificate.SharedKeys.v39183, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove202), (EN.Certificate.SharedKeys.v39261, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39188, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove217), (EN.Certificate.SharedKeys.v39266, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39941, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v40002, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v35455, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove212), (EN.Certificate.SharedKeys.v40361, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40405, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40460, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40409, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40464, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40500, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40546, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09154 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1890889) 67108864, #[(⟨6, 1788, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48048, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09155, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v30406, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove218), (EN.Certificate.SharedKeys.v34793, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove173), (EN.Certificate.SharedKeys.v34940, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove198), (EN.Certificate.SharedKeys.v35283, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v34957, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove219), (EN.Certificate.SharedKeys.v35288, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove175), (EN.Certificate.SharedKeys.v35903, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove199), (EN.Certificate.SharedKeys.v36027, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v32331, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove210), (EN.Certificate.SharedKeys.v38488, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39179, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39257, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39186, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove211), (EN.Certificate.SharedKeys.v39264, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39937, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39998, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v32363, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove216), (EN.Certificate.SharedKeys.v38492, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove181), (EN.Certificate.SharedKeys.v39183, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove202), (EN.Certificate.SharedKeys.v39261, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39188, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove217), (EN.Certificate.SharedKeys.v39266, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39941, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v40002, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v35455, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove212), (EN.Certificate.SharedKeys.v40361, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40405, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40460, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40409, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40464, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40500, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40546, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03148 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2196667) 67108864, #[(⟨5, 254, 1, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 1, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1788, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7101, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7101, 4, 11, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8157, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6654, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03149, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove124), (EN.Certificate.SharedKeys.v09166, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove125), (EN.Certificate.SharedKeys.v12913, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove126), (EN.Certificate.SharedKeys.v12913, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove127), (EN.Certificate.SharedKeys.v14509, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove237), (EN.Certificate.SharedKeys.v11126, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove129), (EN.Certificate.SharedKeys.v14692, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove238), (EN.Certificate.SharedKeys.v14692, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove222), (EN.Certificate.SharedKeys.v15154, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v11254, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove133), (EN.Certificate.SharedKeys.v14847, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove134), (EN.Certificate.SharedKeys.v14847, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove135), (EN.Certificate.SharedKeys.v15210, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove227), (EN.Certificate.SharedKeys.v11796, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove137), (EN.Certificate.SharedKeys.v15468, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove224), (EN.Certificate.SharedKeys.v15468, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove225), (EN.Certificate.SharedKeys.v15653, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03148 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-4133399) 67108864, #[(⟨5, 254, 1, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1751, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7101, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6014, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8157, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2046, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03154, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove124), (EN.Certificate.SharedKeys.v08346, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove142), (EN.Certificate.SharedKeys.v10441, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove143), (EN.Certificate.SharedKeys.v10441, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove144), (EN.Certificate.SharedKeys.v11501, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove145), (EN.Certificate.SharedKeys.v11005, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove146), (EN.Certificate.SharedKeys.v13854, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove147), (EN.Certificate.SharedKeys.v13854, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove148), (EN.Certificate.SharedKeys.v14346, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove149), (EN.Certificate.SharedKeys.v11126, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove129), (EN.Certificate.SharedKeys.v14692, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove238), (EN.Certificate.SharedKeys.v14692, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove222), (EN.Certificate.SharedKeys.v15154, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v11796, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove137), (EN.Certificate.SharedKeys.v15468, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove224), (EN.Certificate.SharedKeys.v15468, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove225), (EN.Certificate.SharedKeys.v15653, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03148 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-789081) 67108864, #[(⟨5, 254, 1, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 1, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1751, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7101, 4, 11, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6014, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8157, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03151, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove124), (EN.Certificate.SharedKeys.v08454, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove228), (EN.Certificate.SharedKeys.v10518, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove152), (EN.Certificate.SharedKeys.v10518, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove155), (EN.Certificate.SharedKeys.v11546, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove153), (EN.Certificate.SharedKeys.v11005, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove146), (EN.Certificate.SharedKeys.v13854, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove147), (EN.Certificate.SharedKeys.v13854, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove148), (EN.Certificate.SharedKeys.v14346, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove149), (EN.Certificate.SharedKeys.v11254, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove133), (EN.Certificate.SharedKeys.v14847, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove134), (EN.Certificate.SharedKeys.v14847, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove135), (EN.Certificate.SharedKeys.v15210, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove227), (EN.Certificate.SharedKeys.v11796, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove137), (EN.Certificate.SharedKeys.v15468, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove224), (EN.Certificate.SharedKeys.v15468, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove225), (EN.Certificate.SharedKeys.v15653, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03148 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-443869) 16777216, #[(⟨5, 254, 1, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03158, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove220), (EN.Certificate.SharedKeys.v06684, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove150), (EN.Certificate.SharedKeys.v08086, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove240), (EN.Certificate.SharedKeys.v10441, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove143), (EN.Certificate.SharedKeys.v11501, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove145), (EN.Certificate.SharedKeys.v10518, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove152), (EN.Certificate.SharedKeys.v11546, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove153), (EN.Certificate.SharedKeys.v13854, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove147), (EN.Certificate.SharedKeys.v14346, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove149), (EN.Certificate.SharedKeys.v12913, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove126), (EN.Certificate.SharedKeys.v14509, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove237), (EN.Certificate.SharedKeys.v14692, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove238), (EN.Certificate.SharedKeys.v15154, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v14847, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove134), (EN.Certificate.SharedKeys.v15210, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove227), (EN.Certificate.SharedKeys.v15468, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove224), (EN.Certificate.SharedKeys.v15653, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11104
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11120

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03148 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-443869) 16777216, #[(⟨5, 254, 1, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03158, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove220), (EN.Certificate.SharedKeys.v06684, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove150), (EN.Certificate.SharedKeys.v08086, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove240), (EN.Certificate.SharedKeys.v10441, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove143), (EN.Certificate.SharedKeys.v11501, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove145), (EN.Certificate.SharedKeys.v10518, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove152), (EN.Certificate.SharedKeys.v11546, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove153), (EN.Certificate.SharedKeys.v13854, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove147), (EN.Certificate.SharedKeys.v14346, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove149), (EN.Certificate.SharedKeys.v12913, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove126), (EN.Certificate.SharedKeys.v14509, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove237), (EN.Certificate.SharedKeys.v14692, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove238), (EN.Certificate.SharedKeys.v15154, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v14847, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove134), (EN.Certificate.SharedKeys.v15210, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove227), (EN.Certificate.SharedKeys.v15468, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove224), (EN.Certificate.SharedKeys.v15653, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09161 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3594415) 67108864, #[(⟨6, 1788, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48051, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114489, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09166, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v17864, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove157), (EN.Certificate.SharedKeys.v19752, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove158), (EN.Certificate.SharedKeys.v19759, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove159), (EN.Certificate.SharedKeys.v21038, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove160), (EN.Certificate.SharedKeys.v22946, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove161), (EN.Certificate.SharedKeys.v27092, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v27114, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove163), (EN.Certificate.SharedKeys.v31176, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v22946, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove165), (EN.Certificate.SharedKeys.v27092, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove166), (EN.Certificate.SharedKeys.v27114, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove167), (EN.Certificate.SharedKeys.v31176, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v30477, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v36889, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v36908, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38062, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v34794, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove173), (EN.Certificate.SharedKeys.v35284, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v35289, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove175), (EN.Certificate.SharedKeys.v36028, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v38489, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39258, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39265, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39999, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v38489, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove181), (EN.Certificate.SharedKeys.v39258, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39265, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39999, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v40362, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40461, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40465, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40547, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09161 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-130447) 4194304, #[(⟨6, 1788, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59126, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114490, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09165, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v18866, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove190), (EN.Certificate.SharedKeys.v19752, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove158), (EN.Certificate.SharedKeys.v20946, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove191), (EN.Certificate.SharedKeys.v21038, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove160), (EN.Certificate.SharedKeys.v26626, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove192), (EN.Certificate.SharedKeys.v27092, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v31003, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove193), (EN.Certificate.SharedKeys.v31176, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v26626, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove194), (EN.Certificate.SharedKeys.v27092, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove166), (EN.Certificate.SharedKeys.v31003, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove195), (EN.Certificate.SharedKeys.v31176, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v35141, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove196), (EN.Certificate.SharedKeys.v36889, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v38024, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38062, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v34941, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove198), (EN.Certificate.SharedKeys.v35284, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v35904, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove199), (EN.Certificate.SharedKeys.v36028, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v39180, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39258, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39938, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39999, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v39180, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove202), (EN.Certificate.SharedKeys.v39258, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39938, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v39999, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v40406, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40461, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40501, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40547, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09161 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1644045) 67108864, #[(⟨6, 1788, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7086, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59126, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114490, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09164, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v18885, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove229), (EN.Certificate.SharedKeys.v19759, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove159), (EN.Certificate.SharedKeys.v20946, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove191), (EN.Certificate.SharedKeys.v21038, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove160), (EN.Certificate.SharedKeys.v26648, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove207), (EN.Certificate.SharedKeys.v27114, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove163), (EN.Certificate.SharedKeys.v31003, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove193), (EN.Certificate.SharedKeys.v31176, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v26648, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove215), (EN.Certificate.SharedKeys.v27114, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove167), (EN.Certificate.SharedKeys.v31003, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove195), (EN.Certificate.SharedKeys.v31176, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v35154, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove209), (EN.Certificate.SharedKeys.v36908, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38024, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38062, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v34958, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove219), (EN.Certificate.SharedKeys.v35289, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove175), (EN.Certificate.SharedKeys.v35904, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove199), (EN.Certificate.SharedKeys.v36028, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v39187, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove211), (EN.Certificate.SharedKeys.v39265, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39938, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39999, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v39187, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove217), (EN.Certificate.SharedKeys.v39265, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39938, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v39999, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v40410, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40465, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40501, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40547, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09161 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (177711) 33554432, #[(⟨6, 1788, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09163, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove221), (EN.Certificate.SharedKeys.v21939, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove206), (EN.Certificate.SharedKeys.v22946, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove161), (EN.Certificate.SharedKeys.v26626, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove192), (EN.Certificate.SharedKeys.v27092, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v26648, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove207), (EN.Certificate.SharedKeys.v27114, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove163), (EN.Certificate.SharedKeys.v31003, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove193), (EN.Certificate.SharedKeys.v31176, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v25321, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove208), (EN.Certificate.SharedKeys.v30477, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v35141, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove196), (EN.Certificate.SharedKeys.v36889, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v35154, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove209), (EN.Certificate.SharedKeys.v36908, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38024, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38062, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v32337, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove210), (EN.Certificate.SharedKeys.v38489, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39180, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39258, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39187, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove211), (EN.Certificate.SharedKeys.v39265, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39938, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39999, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v35458, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove212), (EN.Certificate.SharedKeys.v40362, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40406, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40461, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40410, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40465, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40501, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40547, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (177711) 33554432, #[(⟨6, 1788, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09161 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1813937) 33554432, #[(⟨6, 1788, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48048, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113977, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114040, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114040, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59324, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09162, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v30409, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove218), (EN.Certificate.SharedKeys.v34794, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove173), (EN.Certificate.SharedKeys.v34941, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove198), (EN.Certificate.SharedKeys.v35284, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v34958, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove219), (EN.Certificate.SharedKeys.v35289, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove175), (EN.Certificate.SharedKeys.v35904, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove199), (EN.Certificate.SharedKeys.v36028, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v32337, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove210), (EN.Certificate.SharedKeys.v38489, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39180, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39258, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39187, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove211), (EN.Certificate.SharedKeys.v39265, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39938, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39999, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v32337, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove216), (EN.Certificate.SharedKeys.v38489, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove181), (EN.Certificate.SharedKeys.v39180, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove202), (EN.Certificate.SharedKeys.v39258, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39187, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove217), (EN.Certificate.SharedKeys.v39265, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39938, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v39999, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v35458, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove212), (EN.Certificate.SharedKeys.v40362, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40406, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40461, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40410, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40465, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40501, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40547, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03111 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2011991) 33554432, #[(⟨5, 254, 1, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 1, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1788, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8157, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8157, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03112, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove124), (EN.Certificate.SharedKeys.v09172, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove125), (EN.Certificate.SharedKeys.v12885, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove126), (EN.Certificate.SharedKeys.v13015, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove127), (EN.Certificate.SharedKeys.v14504, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove237), (EN.Certificate.SharedKeys.v11161, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove129), (EN.Certificate.SharedKeys.v14705, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove130), (EN.Certificate.SharedKeys.v14777, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove222), (EN.Certificate.SharedKeys.v15147, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v11161, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove133), (EN.Certificate.SharedKeys.v14705, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove134), (EN.Certificate.SharedKeys.v14777, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove223), (EN.Certificate.SharedKeys.v15147, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove136), (EN.Certificate.SharedKeys.v11802, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove137), (EN.Certificate.SharedKeys.v15459, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove138), (EN.Certificate.SharedKeys.v15494, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove225), (EN.Certificate.SharedKeys.v15640, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03111 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1467453) 67108864, #[(⟨5, 254, 1, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 1, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1751, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03114, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove141), (EN.Certificate.SharedKeys.v08366, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove142), (EN.Certificate.SharedKeys.v10420, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove143), (EN.Certificate.SharedKeys.v10644, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove144), (EN.Certificate.SharedKeys.v11488, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove145), (EN.Certificate.SharedKeys.v11019, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove146), (EN.Certificate.SharedKeys.v13834, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove147), (EN.Certificate.SharedKeys.v13973, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove148), (EN.Certificate.SharedKeys.v14334, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove149), (EN.Certificate.SharedKeys.v11161, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove129), (EN.Certificate.SharedKeys.v14705, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove130), (EN.Certificate.SharedKeys.v14777, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove222), (EN.Certificate.SharedKeys.v15147, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v11802, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove137), (EN.Certificate.SharedKeys.v15459, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove138), (EN.Certificate.SharedKeys.v15494, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove225), (EN.Certificate.SharedKeys.v15640, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1467453) 67108864, #[(⟨5, 254, 1, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 1, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1751, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03111 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (271) 131072, #[(⟨5, 254, 1, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 1, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7101, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6014, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7166, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03122, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove124), (EN.Certificate.SharedKeys.v06664, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove150), (EN.Certificate.SharedKeys.v08074, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove240), (EN.Certificate.SharedKeys.v10420, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove143), (EN.Certificate.SharedKeys.v11488, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove145), (EN.Certificate.SharedKeys.v10420, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove152), (EN.Certificate.SharedKeys.v11488, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove153), (EN.Certificate.SharedKeys.v13834, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove147), (EN.Certificate.SharedKeys.v14334, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove149), (EN.Certificate.SharedKeys.v12885, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove126), (EN.Certificate.SharedKeys.v14504, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove237), (EN.Certificate.SharedKeys.v14705, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove130), (EN.Certificate.SharedKeys.v15147, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v14705, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove134), (EN.Certificate.SharedKeys.v15147, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove136), (EN.Certificate.SharedKeys.v15459, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove138), (EN.Certificate.SharedKeys.v15640, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03111 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-963561) 67108864, #[(⟨5, 254, 1, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 1, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 766, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7101, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6014, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7166, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03118, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove124), (EN.Certificate.SharedKeys.v06775, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove154), (EN.Certificate.SharedKeys.v08074, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove240), (EN.Certificate.SharedKeys.v10644, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove144), (EN.Certificate.SharedKeys.v11488, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove145), (EN.Certificate.SharedKeys.v10644, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove155), (EN.Certificate.SharedKeys.v11488, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove153), (EN.Certificate.SharedKeys.v13973, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove148), (EN.Certificate.SharedKeys.v14334, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove149), (EN.Certificate.SharedKeys.v13015, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove127), (EN.Certificate.SharedKeys.v14504, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove237), (EN.Certificate.SharedKeys.v14777, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove222), (EN.Certificate.SharedKeys.v15147, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v14777, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove223), (EN.Certificate.SharedKeys.v15147, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove136), (EN.Certificate.SharedKeys.v15494, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove225), (EN.Certificate.SharedKeys.v15640, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09167 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-6402243) 67108864, #[(⟨6, 1788, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15356, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113657, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61180, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114495, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09172, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v17865, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove157), (EN.Certificate.SharedKeys.v19754, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove158), (EN.Certificate.SharedKeys.v19754, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove159), (EN.Certificate.SharedKeys.v21039, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove160), (EN.Certificate.SharedKeys.v22943, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove161), (EN.Certificate.SharedKeys.v27094, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v27094, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove163), (EN.Certificate.SharedKeys.v31177, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v22954, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove165), (EN.Certificate.SharedKeys.v27107, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove166), (EN.Certificate.SharedKeys.v27107, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove167), (EN.Certificate.SharedKeys.v31182, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v30475, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v36893, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v36893, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38063, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v34795, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove173), (EN.Certificate.SharedKeys.v35285, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v35285, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove175), (EN.Certificate.SharedKeys.v36029, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v38490, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39259, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39259, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v40000, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v38493, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove181), (EN.Certificate.SharedKeys.v39263, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39263, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v40003, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v40363, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40462, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40462, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40548, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09167 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-243887) 33554432, #[(⟨6, 1788, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09171, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove189), (EN.Certificate.SharedKeys.v18871, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove190), (EN.Certificate.SharedKeys.v19754, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove158), (EN.Certificate.SharedKeys.v20948, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove191), (EN.Certificate.SharedKeys.v21039, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove160), (EN.Certificate.SharedKeys.v26628, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove192), (EN.Certificate.SharedKeys.v27094, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v31004, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove193), (EN.Certificate.SharedKeys.v31177, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v26641, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove194), (EN.Certificate.SharedKeys.v27107, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove166), (EN.Certificate.SharedKeys.v31014, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove195), (EN.Certificate.SharedKeys.v31182, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v35140, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove196), (EN.Certificate.SharedKeys.v36893, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v38025, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38063, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v34945, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove198), (EN.Certificate.SharedKeys.v35285, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v35905, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove199), (EN.Certificate.SharedKeys.v36029, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v39181, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39259, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39939, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v40000, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v39185, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove202), (EN.Certificate.SharedKeys.v39263, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39942, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v40003, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v40407, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40462, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40502, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40548, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-243887) 33554432, #[(⟨6, 1788, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09167 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-4433745) 67108864, #[(⟨6, 1788, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39533, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111598, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113656, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09170, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v21935, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove206), (EN.Certificate.SharedKeys.v22943, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove161), (EN.Certificate.SharedKeys.v26628, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove192), (EN.Certificate.SharedKeys.v27094, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v26628, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove207), (EN.Certificate.SharedKeys.v27094, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove163), (EN.Certificate.SharedKeys.v31004, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove193), (EN.Certificate.SharedKeys.v31177, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v25319, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove208), (EN.Certificate.SharedKeys.v30475, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v35140, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove196), (EN.Certificate.SharedKeys.v36893, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v35140, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove209), (EN.Certificate.SharedKeys.v36893, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38025, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38063, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v32332, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove210), (EN.Certificate.SharedKeys.v38490, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39181, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39259, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39181, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove211), (EN.Certificate.SharedKeys.v39259, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39939, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v40000, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v35456, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove212), (EN.Certificate.SharedKeys.v40363, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40407, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40462, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40407, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40462, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40502, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40548, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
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

end EN.Certificate.ReplayDegreeRows.Rows11120
end
