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
namespace EN.Certificate.ReplayDegreeRows.Rows11008

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03219 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3590935) 67108864, #[(⟨5, 254, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 766, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7101, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6654, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6142, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03226, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove124), (EN.Certificate.SharedKeys.v06795, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove154), (EN.Certificate.SharedKeys.v08109, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove151), (EN.Certificate.SharedKeys.v10721, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove144), (EN.Certificate.SharedKeys.v11578, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove145), (EN.Certificate.SharedKeys.v10721, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove155), (EN.Certificate.SharedKeys.v11578, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove153), (EN.Certificate.SharedKeys.v14007, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove148), (EN.Certificate.SharedKeys.v14375, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove149), (EN.Certificate.SharedKeys.v12964, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove127), (EN.Certificate.SharedKeys.v14494, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove128), (EN.Certificate.SharedKeys.v14860, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove131), (EN.Certificate.SharedKeys.v15199, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v14860, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove135), (EN.Certificate.SharedKeys.v15199, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove136), (EN.Certificate.SharedKeys.v15507, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove139), (EN.Certificate.SharedKeys.v15678, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09088 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-377031) 8388608, #[(⟨6, 1788, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15356, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113657, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61180, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114495, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09093, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v17851, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove157), (EN.Certificate.SharedKeys.v19726, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove158), (EN.Certificate.SharedKeys.v19726, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove159), (EN.Certificate.SharedKeys.v21026, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove160), (EN.Certificate.SharedKeys.v22916, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove161), (EN.Certificate.SharedKeys.v27052, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v27052, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove163), (EN.Certificate.SharedKeys.v31150, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v22924, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove165), (EN.Certificate.SharedKeys.v27063, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove166), (EN.Certificate.SharedKeys.v27063, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove167), (EN.Certificate.SharedKeys.v31159, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v30456, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v36863, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v36863, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38034, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v34784, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove173), (EN.Certificate.SharedKeys.v35265, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v35265, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove175), (EN.Certificate.SharedKeys.v36011, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v38455, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39201, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39201, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39953, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v38463, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove181), (EN.Certificate.SharedKeys.v39212, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39212, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39962, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v40346, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40445, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40445, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40535, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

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
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09088 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (405809) 33554432, #[(⟨6, 1788, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7086, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09092, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove189), (EN.Certificate.SharedKeys.v18877, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove190), (EN.Certificate.SharedKeys.v19726, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove158), (EN.Certificate.SharedKeys.v20931, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove191), (EN.Certificate.SharedKeys.v21026, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove160), (EN.Certificate.SharedKeys.v26597, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove192), (EN.Certificate.SharedKeys.v27052, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v30975, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove193), (EN.Certificate.SharedKeys.v31150, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v26607, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove194), (EN.Certificate.SharedKeys.v27063, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove166), (EN.Certificate.SharedKeys.v30983, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove195), (EN.Certificate.SharedKeys.v31159, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v35146, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove196), (EN.Certificate.SharedKeys.v36863, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v38010, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38034, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v34952, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove198), (EN.Certificate.SharedKeys.v35265, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v35887, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove199), (EN.Certificate.SharedKeys.v36011, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v39123, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39201, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39892, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39953, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v39134, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove202), (EN.Certificate.SharedKeys.v39212, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39901, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v39962, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v40390, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40445, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40489, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40535, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (405809) 33554432, #[(⟨6, 1788, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7086, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09088 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-177617) 33554432, #[(⟨6, 1788, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39533, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111598, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113656, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09091, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v21927, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove206), (EN.Certificate.SharedKeys.v22916, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove161), (EN.Certificate.SharedKeys.v26597, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove192), (EN.Certificate.SharedKeys.v27052, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v26597, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove207), (EN.Certificate.SharedKeys.v27052, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove163), (EN.Certificate.SharedKeys.v30975, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove193), (EN.Certificate.SharedKeys.v31150, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v25310, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove208), (EN.Certificate.SharedKeys.v30456, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v35146, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove196), (EN.Certificate.SharedKeys.v36863, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v35146, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove209), (EN.Certificate.SharedKeys.v36863, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38010, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38034, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v32341, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove210), (EN.Certificate.SharedKeys.v38455, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39123, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39201, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39123, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove211), (EN.Certificate.SharedKeys.v39201, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39892, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39953, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v35463, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove212), (EN.Certificate.SharedKeys.v40346, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40390, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40445, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40390, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40445, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40489, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40535, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09088 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-91471) 4194304, #[(⟨6, 1788, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111598, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113656, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09090, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v21947, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove214), (EN.Certificate.SharedKeys.v22924, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove165), (EN.Certificate.SharedKeys.v26607, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove194), (EN.Certificate.SharedKeys.v27063, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove166), (EN.Certificate.SharedKeys.v26607, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove215), (EN.Certificate.SharedKeys.v27063, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove167), (EN.Certificate.SharedKeys.v30983, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove195), (EN.Certificate.SharedKeys.v31159, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v25310, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove208), (EN.Certificate.SharedKeys.v30456, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v35146, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove196), (EN.Certificate.SharedKeys.v36863, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v35146, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove209), (EN.Certificate.SharedKeys.v36863, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38010, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38034, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v32367, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove216), (EN.Certificate.SharedKeys.v38463, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove181), (EN.Certificate.SharedKeys.v39134, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove202), (EN.Certificate.SharedKeys.v39212, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39134, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove217), (EN.Certificate.SharedKeys.v39212, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39901, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v39962, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v35463, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove212), (EN.Certificate.SharedKeys.v40346, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40390, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40445, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40390, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40445, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40489, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40535, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09088 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-73599) 67108864, #[(⟨6, 1788, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48048, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59132, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61176, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09089, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v30413, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove218), (EN.Certificate.SharedKeys.v34784, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove173), (EN.Certificate.SharedKeys.v34952, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove198), (EN.Certificate.SharedKeys.v35265, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v34952, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove219), (EN.Certificate.SharedKeys.v35265, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove175), (EN.Certificate.SharedKeys.v35887, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove199), (EN.Certificate.SharedKeys.v36011, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v32341, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove210), (EN.Certificate.SharedKeys.v38455, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39123, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39201, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39123, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove211), (EN.Certificate.SharedKeys.v39201, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39892, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39953, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v32367, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove216), (EN.Certificate.SharedKeys.v38463, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove181), (EN.Certificate.SharedKeys.v39134, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove202), (EN.Certificate.SharedKeys.v39212, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39134, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove217), (EN.Certificate.SharedKeys.v39212, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39901, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v39962, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v35463, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove212), (EN.Certificate.SharedKeys.v40346, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40390, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40445, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40390, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40445, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40489, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40535, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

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
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03235 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-472553) 33554432, #[(⟨5, 254, 3, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 3, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1788, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7101, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -4), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6654, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8159, 8, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03236, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove124), (EN.Certificate.SharedKeys.v09098, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove125), (EN.Certificate.SharedKeys.v12853, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove126), (EN.Certificate.SharedKeys.v12853, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove127), (EN.Certificate.SharedKeys.v14510, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove128), (EN.Certificate.SharedKeys.v11207, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove129), (EN.Certificate.SharedKeys.v14762, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove130), (EN.Certificate.SharedKeys.v14762, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove131), (EN.Certificate.SharedKeys.v15211, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v11207, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove133), (EN.Certificate.SharedKeys.v14762, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove134), (EN.Certificate.SharedKeys.v14762, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove135), (EN.Certificate.SharedKeys.v15211, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove136), (EN.Certificate.SharedKeys.v11830, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove137), (EN.Certificate.SharedKeys.v15501, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove138), (EN.Certificate.SharedKeys.v15501, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove139), (EN.Certificate.SharedKeys.v15684, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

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
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03235 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-195653) 33554432, #[(⟨5, 254, 3, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 3, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1751, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7101, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6014, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 2046, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03238, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove141), (EN.Certificate.SharedKeys.v08474, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove142), (EN.Certificate.SharedKeys.v10574, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove143), (EN.Certificate.SharedKeys.v10574, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove144), (EN.Certificate.SharedKeys.v11584, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove145), (EN.Certificate.SharedKeys.v11074, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove146), (EN.Certificate.SharedKeys.v13947, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove147), (EN.Certificate.SharedKeys.v13947, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove148), (EN.Certificate.SharedKeys.v14380, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove149), (EN.Certificate.SharedKeys.v11207, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove129), (EN.Certificate.SharedKeys.v14762, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove130), (EN.Certificate.SharedKeys.v14762, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove131), (EN.Certificate.SharedKeys.v15211, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v11830, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove137), (EN.Certificate.SharedKeys.v15501, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove138), (EN.Certificate.SharedKeys.v15501, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove139), (EN.Certificate.SharedKeys.v15684, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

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

noncomputable def row9 : WeightedRow := ⟨mkRat (-195653) 33554432, #[(⟨5, 254, 3, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 3, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1751, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7101, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6014, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 2046, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03235 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1028043) 33554432, #[(⟨5, 254, 3, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 3, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 766, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7101, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6014, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6654, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6142, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03242, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove220), (EN.Certificate.SharedKeys.v06731, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove150), (EN.Certificate.SharedKeys.v08120, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove151), (EN.Certificate.SharedKeys.v10574, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove143), (EN.Certificate.SharedKeys.v11584, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove145), (EN.Certificate.SharedKeys.v10574, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove152), (EN.Certificate.SharedKeys.v11584, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove153), (EN.Certificate.SharedKeys.v13947, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove147), (EN.Certificate.SharedKeys.v14380, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove149), (EN.Certificate.SharedKeys.v12853, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove126), (EN.Certificate.SharedKeys.v14510, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove128), (EN.Certificate.SharedKeys.v14762, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove130), (EN.Certificate.SharedKeys.v15211, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v14762, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove134), (EN.Certificate.SharedKeys.v15211, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove136), (EN.Certificate.SharedKeys.v15501, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove138), (EN.Certificate.SharedKeys.v15684, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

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

noncomputable def row11 : WeightedRow := ⟨mkRat (-1028043) 33554432, #[(⟨5, 254, 3, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 3, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 766, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7101, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6014, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6654, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6142, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09094 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-91557) 16777216, #[(⟨6, 1788, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15356, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48051, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113657, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61180, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 114169, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114489, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114495, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09098, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v17852, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove157), (EN.Certificate.SharedKeys.v19727, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove158), (EN.Certificate.SharedKeys.v19727, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove159), (EN.Certificate.SharedKeys.v21027, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove160), (EN.Certificate.SharedKeys.v22917, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove161), (EN.Certificate.SharedKeys.v27053, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v27053, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove163), (EN.Certificate.SharedKeys.v31152, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v22917, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove165), (EN.Certificate.SharedKeys.v27053, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove166), (EN.Certificate.SharedKeys.v27053, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove167), (EN.Certificate.SharedKeys.v31152, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v30457, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v36864, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v36864, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38035, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v34785, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove173), (EN.Certificate.SharedKeys.v35266, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v35266, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove175), (EN.Certificate.SharedKeys.v36012, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v38456, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39202, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39202, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39954, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v38456, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove181), (EN.Certificate.SharedKeys.v39202, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39202, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39954, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v40347, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40446, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40446, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40536, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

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
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09094 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1087905) 67108864, #[(⟨6, 1788, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7086, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59126, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114490, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09097, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove189), (EN.Certificate.SharedKeys.v18878, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove190), (EN.Certificate.SharedKeys.v19727, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove158), (EN.Certificate.SharedKeys.v20932, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove191), (EN.Certificate.SharedKeys.v21027, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove160), (EN.Certificate.SharedKeys.v26598, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove192), (EN.Certificate.SharedKeys.v27053, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v30976, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove193), (EN.Certificate.SharedKeys.v31152, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v26598, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove194), (EN.Certificate.SharedKeys.v27053, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove166), (EN.Certificate.SharedKeys.v30976, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove195), (EN.Certificate.SharedKeys.v31152, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v35148, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove196), (EN.Certificate.SharedKeys.v36864, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v38011, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38035, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v34953, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove198), (EN.Certificate.SharedKeys.v35266, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v35888, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove199), (EN.Certificate.SharedKeys.v36012, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v39124, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39202, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39893, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39954, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v39124, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove202), (EN.Certificate.SharedKeys.v39202, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39893, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v39954, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v40391, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40446, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40490, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40536, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1087905) 67108864, #[(⟨6, 1788, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7086, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59126, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114490, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09094 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-732925) 67108864, #[(⟨6, 1788, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111598, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113656, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09096, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove221), (EN.Certificate.SharedKeys.v21930, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove206), (EN.Certificate.SharedKeys.v22917, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove161), (EN.Certificate.SharedKeys.v26598, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove192), (EN.Certificate.SharedKeys.v27053, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v26598, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove207), (EN.Certificate.SharedKeys.v27053, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove163), (EN.Certificate.SharedKeys.v30976, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove193), (EN.Certificate.SharedKeys.v31152, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v25313, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove208), (EN.Certificate.SharedKeys.v30457, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v35148, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove196), (EN.Certificate.SharedKeys.v36864, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v35148, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove209), (EN.Certificate.SharedKeys.v36864, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38011, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38035, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v32346, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove210), (EN.Certificate.SharedKeys.v38456, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39124, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39202, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39124, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove211), (EN.Certificate.SharedKeys.v39202, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39893, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39954, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v35465, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove212), (EN.Certificate.SharedKeys.v40347, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40391, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40446, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40391, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40446, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40490, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40536, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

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

end EN.Certificate.ReplayDegreeRows.Rows11008
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11024

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09094 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-732925) 67108864, #[(⟨6, 1788, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111598, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113656, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09096, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove221), (EN.Certificate.SharedKeys.v21930, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove206), (EN.Certificate.SharedKeys.v22917, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove161), (EN.Certificate.SharedKeys.v26598, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove192), (EN.Certificate.SharedKeys.v27053, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v26598, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove207), (EN.Certificate.SharedKeys.v27053, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove163), (EN.Certificate.SharedKeys.v30976, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove193), (EN.Certificate.SharedKeys.v31152, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v25313, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove208), (EN.Certificate.SharedKeys.v30457, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v35148, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove196), (EN.Certificate.SharedKeys.v36864, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v35148, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove209), (EN.Certificate.SharedKeys.v36864, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38011, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38035, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v32346, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove210), (EN.Certificate.SharedKeys.v38456, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39124, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39202, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39124, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove211), (EN.Certificate.SharedKeys.v39202, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39893, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39954, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v35465, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove212), (EN.Certificate.SharedKeys.v40347, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40391, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40446, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40391, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40446, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40490, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40536, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09094 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1084199) 67108864, #[(⟨6, 1788, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48048, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59132, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61176, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113977, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114040, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 114041, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 114168, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59324, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09095, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v30414, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove218), (EN.Certificate.SharedKeys.v34785, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove173), (EN.Certificate.SharedKeys.v34953, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove198), (EN.Certificate.SharedKeys.v35266, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v34953, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove219), (EN.Certificate.SharedKeys.v35266, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove175), (EN.Certificate.SharedKeys.v35888, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove199), (EN.Certificate.SharedKeys.v36012, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v32346, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove210), (EN.Certificate.SharedKeys.v38456, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39124, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39202, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39124, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove211), (EN.Certificate.SharedKeys.v39202, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39893, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39954, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v32346, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove216), (EN.Certificate.SharedKeys.v38456, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove181), (EN.Certificate.SharedKeys.v39124, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove202), (EN.Certificate.SharedKeys.v39202, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39124, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove217), (EN.Certificate.SharedKeys.v39202, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39893, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v39954, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v35465, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove212), (EN.Certificate.SharedKeys.v40347, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40391, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40446, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40391, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40446, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40490, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40536, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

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
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09099 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-238251) 16777216, #[(⟨6, 1788, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15356, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113657, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61180, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114495, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09104, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v17853, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove157), (EN.Certificate.SharedKeys.v19729, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove158), (EN.Certificate.SharedKeys.v19729, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove159), (EN.Certificate.SharedKeys.v21028, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove160), (EN.Certificate.SharedKeys.v22919, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove161), (EN.Certificate.SharedKeys.v27055, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v27055, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove163), (EN.Certificate.SharedKeys.v31153, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v22926, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove165), (EN.Certificate.SharedKeys.v27065, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove166), (EN.Certificate.SharedKeys.v27065, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove167), (EN.Certificate.SharedKeys.v31160, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v30459, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v36866, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v36866, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38036, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v34780, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove173), (EN.Certificate.SharedKeys.v35259, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v35259, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove175), (EN.Certificate.SharedKeys.v36006, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v38457, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39203, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39203, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39955, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v38464, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove181), (EN.Certificate.SharedKeys.v39213, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39213, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39963, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v40348, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40447, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40447, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40537, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09099 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1214299) 67108864, #[(⟨6, 1788, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09103, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove189), (EN.Certificate.SharedKeys.v18879, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove190), (EN.Certificate.SharedKeys.v19729, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove158), (EN.Certificate.SharedKeys.v20933, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove191), (EN.Certificate.SharedKeys.v21028, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove160), (EN.Certificate.SharedKeys.v26599, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove192), (EN.Certificate.SharedKeys.v27055, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v30977, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove193), (EN.Certificate.SharedKeys.v31153, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v26608, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove194), (EN.Certificate.SharedKeys.v27065, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove166), (EN.Certificate.SharedKeys.v30984, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove195), (EN.Certificate.SharedKeys.v31160, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v35151, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove196), (EN.Certificate.SharedKeys.v36866, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v38012, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38036, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v34949, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove198), (EN.Certificate.SharedKeys.v35259, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v35882, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove199), (EN.Certificate.SharedKeys.v36006, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v39125, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39203, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39894, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39955, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v39135, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove202), (EN.Certificate.SharedKeys.v39213, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39902, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v39963, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v40392, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40447, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40491, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40537, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1214299) 67108864, #[(⟨6, 1788, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09099 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1063211) 16777216, #[(⟨6, 1788, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39533, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111598, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113656, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09102, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v21931, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove206), (EN.Certificate.SharedKeys.v22919, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove161), (EN.Certificate.SharedKeys.v26599, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove192), (EN.Certificate.SharedKeys.v27055, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v26599, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove207), (EN.Certificate.SharedKeys.v27055, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove163), (EN.Certificate.SharedKeys.v30977, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove193), (EN.Certificate.SharedKeys.v31153, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v25316, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove208), (EN.Certificate.SharedKeys.v30459, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v35151, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove196), (EN.Certificate.SharedKeys.v36866, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v35151, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove209), (EN.Certificate.SharedKeys.v36866, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38012, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38036, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v32343, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove210), (EN.Certificate.SharedKeys.v38457, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39125, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39203, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39125, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove211), (EN.Certificate.SharedKeys.v39203, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39894, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39955, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v35467, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove212), (EN.Certificate.SharedKeys.v40348, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40392, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40447, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40392, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40447, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40491, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40537, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09099 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-670805) 33554432, #[(⟨6, 1788, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111598, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113656, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09101, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v21948, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove214), (EN.Certificate.SharedKeys.v22926, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove165), (EN.Certificate.SharedKeys.v26608, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove194), (EN.Certificate.SharedKeys.v27065, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove166), (EN.Certificate.SharedKeys.v26608, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove215), (EN.Certificate.SharedKeys.v27065, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove167), (EN.Certificate.SharedKeys.v30984, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove195), (EN.Certificate.SharedKeys.v31160, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v25316, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove208), (EN.Certificate.SharedKeys.v30459, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v35151, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove196), (EN.Certificate.SharedKeys.v36866, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v35151, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove209), (EN.Certificate.SharedKeys.v36866, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38012, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38036, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v32357, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove216), (EN.Certificate.SharedKeys.v38464, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove181), (EN.Certificate.SharedKeys.v39135, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove202), (EN.Certificate.SharedKeys.v39213, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39135, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove217), (EN.Certificate.SharedKeys.v39213, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39902, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v39963, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v35467, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove212), (EN.Certificate.SharedKeys.v40348, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40392, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40447, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40392, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40447, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40491, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40537, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09099 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-16189) 524288, #[(⟨6, 1788, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48048, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59132, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61176, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09100, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v30400, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove218), (EN.Certificate.SharedKeys.v34780, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove173), (EN.Certificate.SharedKeys.v34949, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove198), (EN.Certificate.SharedKeys.v35259, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v34949, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove219), (EN.Certificate.SharedKeys.v35259, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove175), (EN.Certificate.SharedKeys.v35882, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove199), (EN.Certificate.SharedKeys.v36006, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v32343, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove210), (EN.Certificate.SharedKeys.v38457, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39125, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39203, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39125, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove211), (EN.Certificate.SharedKeys.v39203, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39894, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39955, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v32357, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove216), (EN.Certificate.SharedKeys.v38464, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove181), (EN.Certificate.SharedKeys.v39135, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove202), (EN.Certificate.SharedKeys.v39213, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39135, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove217), (EN.Certificate.SharedKeys.v39213, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39902, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v39963, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v35467, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove212), (EN.Certificate.SharedKeys.v40348, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40392, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40447, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40392, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40447, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40491, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40537, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03247 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1520953) 67108864, #[(⟨5, 254, 3, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 3, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1788, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8157, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8157, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 11, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8159, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03248, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove124), (EN.Certificate.SharedKeys.v09110, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove125), (EN.Certificate.SharedKeys.v12872, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove126), (EN.Certificate.SharedKeys.v12983, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove127), (EN.Certificate.SharedKeys.v14529, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove128), (EN.Certificate.SharedKeys.v11100, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove129), (EN.Certificate.SharedKeys.v14755, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove130), (EN.Certificate.SharedKeys.v14809, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove222), (EN.Certificate.SharedKeys.v15228, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v11100, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove133), (EN.Certificate.SharedKeys.v14755, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove134), (EN.Certificate.SharedKeys.v14809, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove223), (EN.Certificate.SharedKeys.v15228, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove136), (EN.Certificate.SharedKeys.v11785, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove137), (EN.Certificate.SharedKeys.v15444, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove224), (EN.Certificate.SharedKeys.v15449, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove225), (EN.Certificate.SharedKeys.v15689, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03247 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-581) 8388608, #[(⟨5, 254, 3, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 3, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1751, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03250, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove141), (EN.Certificate.SharedKeys.v08413, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove142), (EN.Certificate.SharedKeys.v10553, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove143), (EN.Certificate.SharedKeys.v10679, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove144), (EN.Certificate.SharedKeys.v11589, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove145), (EN.Certificate.SharedKeys.v10993, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove146), (EN.Certificate.SharedKeys.v13953, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove147), (EN.Certificate.SharedKeys.v14013, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove148), (EN.Certificate.SharedKeys.v14384, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove149), (EN.Certificate.SharedKeys.v11100, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove129), (EN.Certificate.SharedKeys.v14755, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove130), (EN.Certificate.SharedKeys.v14809, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove222), (EN.Certificate.SharedKeys.v15228, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v11785, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove137), (EN.Certificate.SharedKeys.v15444, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove224), (EN.Certificate.SharedKeys.v15449, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove225), (EN.Certificate.SharedKeys.v15689, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-581) 8388608, #[(⟨5, 254, 3, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 3, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1751, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03247 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2707189) 67108864, #[(⟨5, 254, 3, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 3, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7101, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6014, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6654, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7166, 3, 11, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6142, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03258, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove124), (EN.Certificate.SharedKeys.v06737, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove150), (EN.Certificate.SharedKeys.v08129, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove151), (EN.Certificate.SharedKeys.v10553, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove143), (EN.Certificate.SharedKeys.v11589, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove145), (EN.Certificate.SharedKeys.v10553, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove152), (EN.Certificate.SharedKeys.v11589, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove153), (EN.Certificate.SharedKeys.v13953, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove147), (EN.Certificate.SharedKeys.v14384, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove149), (EN.Certificate.SharedKeys.v12872, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove126), (EN.Certificate.SharedKeys.v14529, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove128), (EN.Certificate.SharedKeys.v14755, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove130), (EN.Certificate.SharedKeys.v15228, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v14755, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove134), (EN.Certificate.SharedKeys.v15228, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove136), (EN.Certificate.SharedKeys.v15444, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove224), (EN.Certificate.SharedKeys.v15689, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03247 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-709749) 33554432, #[(⟨5, 254, 3, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 3, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 766, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7101, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6014, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6654, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7166, 3, 11, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6142, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03254, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove124), (EN.Certificate.SharedKeys.v06801, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove154), (EN.Certificate.SharedKeys.v08129, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove151), (EN.Certificate.SharedKeys.v10679, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove144), (EN.Certificate.SharedKeys.v11589, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove145), (EN.Certificate.SharedKeys.v10679, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove155), (EN.Certificate.SharedKeys.v11589, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove153), (EN.Certificate.SharedKeys.v14013, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove148), (EN.Certificate.SharedKeys.v14384, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove149), (EN.Certificate.SharedKeys.v12983, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove127), (EN.Certificate.SharedKeys.v14529, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove128), (EN.Certificate.SharedKeys.v14809, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove222), (EN.Certificate.SharedKeys.v15228, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v14809, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove223), (EN.Certificate.SharedKeys.v15228, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove136), (EN.Certificate.SharedKeys.v15449, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove225), (EN.Certificate.SharedKeys.v15689, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09105 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-68859) 8388608, #[(⟨6, 1788, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15356, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113657, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61180, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114495, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09110, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v17854, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove157), (EN.Certificate.SharedKeys.v19730, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove158), (EN.Certificate.SharedKeys.v19730, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove159), (EN.Certificate.SharedKeys.v21029, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove160), (EN.Certificate.SharedKeys.v22922, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove161), (EN.Certificate.SharedKeys.v27057, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v27057, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove163), (EN.Certificate.SharedKeys.v31154, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v22929, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove165), (EN.Certificate.SharedKeys.v27067, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove166), (EN.Certificate.SharedKeys.v27067, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove167), (EN.Certificate.SharedKeys.v31161, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v30464, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v36870, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v36870, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38040, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v34786, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove173), (EN.Certificate.SharedKeys.v35267, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v35267, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove175), (EN.Certificate.SharedKeys.v36013, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v38460, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39207, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39207, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39959, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v38467, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove181), (EN.Certificate.SharedKeys.v39217, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39217, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39967, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v40352, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40448, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40448, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40538, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09105 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-724165) 67108864, #[(⟨6, 1788, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7086, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09109, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove189), (EN.Certificate.SharedKeys.v18862, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove190), (EN.Certificate.SharedKeys.v19730, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove158), (EN.Certificate.SharedKeys.v20934, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove191), (EN.Certificate.SharedKeys.v21029, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove160), (EN.Certificate.SharedKeys.v26601, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove192), (EN.Certificate.SharedKeys.v27057, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v30978, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove193), (EN.Certificate.SharedKeys.v31154, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v26610, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove194), (EN.Certificate.SharedKeys.v27067, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove166), (EN.Certificate.SharedKeys.v30985, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove195), (EN.Certificate.SharedKeys.v31161, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v35150, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove196), (EN.Certificate.SharedKeys.v36870, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v38013, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38040, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v34931, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove198), (EN.Certificate.SharedKeys.v35267, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v35889, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove199), (EN.Certificate.SharedKeys.v36013, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v39129, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39207, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39898, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39959, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v39139, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove202), (EN.Certificate.SharedKeys.v39217, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39906, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v39967, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v40393, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40448, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40492, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40538, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-724165) 67108864, #[(⟨6, 1788, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7086, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows11024
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11040

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09105 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1564115) 67108864, #[(⟨6, 1788, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39533, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111598, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113656, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09108, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v21933, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove206), (EN.Certificate.SharedKeys.v22922, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove161), (EN.Certificate.SharedKeys.v26601, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove192), (EN.Certificate.SharedKeys.v27057, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v26601, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove207), (EN.Certificate.SharedKeys.v27057, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove163), (EN.Certificate.SharedKeys.v30978, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove193), (EN.Certificate.SharedKeys.v31154, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v25317, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove208), (EN.Certificate.SharedKeys.v30464, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v35150, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove196), (EN.Certificate.SharedKeys.v36870, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v35150, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove209), (EN.Certificate.SharedKeys.v36870, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38013, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38040, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v32347, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove210), (EN.Certificate.SharedKeys.v38460, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39129, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39207, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39129, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove211), (EN.Certificate.SharedKeys.v39207, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39898, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39959, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v35469, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove212), (EN.Certificate.SharedKeys.v40352, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40393, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40448, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40393, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40448, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40492, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40538, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09105 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-401377) 33554432, #[(⟨6, 1788, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111598, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113656, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09107, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v21950, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove214), (EN.Certificate.SharedKeys.v22929, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove165), (EN.Certificate.SharedKeys.v26610, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove194), (EN.Certificate.SharedKeys.v27067, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove166), (EN.Certificate.SharedKeys.v26610, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove215), (EN.Certificate.SharedKeys.v27067, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove167), (EN.Certificate.SharedKeys.v30985, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove195), (EN.Certificate.SharedKeys.v31161, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v25317, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove208), (EN.Certificate.SharedKeys.v30464, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v35150, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove196), (EN.Certificate.SharedKeys.v36870, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v35150, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove209), (EN.Certificate.SharedKeys.v36870, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38013, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38040, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v32368, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove216), (EN.Certificate.SharedKeys.v38467, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove181), (EN.Certificate.SharedKeys.v39139, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove202), (EN.Certificate.SharedKeys.v39217, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39139, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove217), (EN.Certificate.SharedKeys.v39217, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39906, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v39967, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v35469, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove212), (EN.Certificate.SharedKeys.v40352, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40393, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40448, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40393, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40448, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40492, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40538, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09105 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-3832675) 67108864, #[(⟨6, 1788, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48048, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59132, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61176, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09106, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v30415, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove218), (EN.Certificate.SharedKeys.v34786, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove173), (EN.Certificate.SharedKeys.v34931, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove198), (EN.Certificate.SharedKeys.v35267, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v34931, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove219), (EN.Certificate.SharedKeys.v35267, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove175), (EN.Certificate.SharedKeys.v35889, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove199), (EN.Certificate.SharedKeys.v36013, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v32347, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove210), (EN.Certificate.SharedKeys.v38460, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39129, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39207, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39129, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove211), (EN.Certificate.SharedKeys.v39207, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39898, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39959, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v32368, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove216), (EN.Certificate.SharedKeys.v38467, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove181), (EN.Certificate.SharedKeys.v39139, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove202), (EN.Certificate.SharedKeys.v39217, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39139, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove217), (EN.Certificate.SharedKeys.v39217, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39906, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v39967, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v35469, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove212), (EN.Certificate.SharedKeys.v40352, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40393, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40448, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40393, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40448, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40492, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40538, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03127 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1715357) 33554432, #[(⟨5, 254, 1, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1788, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 4, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03128, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove124), (EN.Certificate.SharedKeys.v09117, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove125), (EN.Certificate.SharedKeys.v12841, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove126), (EN.Certificate.SharedKeys.v12977, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove127), (EN.Certificate.SharedKeys.v14499, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove226), (EN.Certificate.SharedKeys.v11140, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove129), (EN.Certificate.SharedKeys.v14691, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove130), (EN.Certificate.SharedKeys.v14763, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove222), (EN.Certificate.SharedKeys.v15140, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v11221, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove133), (EN.Certificate.SharedKeys.v14737, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove134), (EN.Certificate.SharedKeys.v14865, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove135), (EN.Certificate.SharedKeys.v15205, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove227), (EN.Certificate.SharedKeys.v11812, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove137), (EN.Certificate.SharedKeys.v15465, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove138), (EN.Certificate.SharedKeys.v15503, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove225), (EN.Certificate.SharedKeys.v15646, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03127 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-951253) 16777216, #[(⟨5, 254, 1, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 1, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1751, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 4, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03133, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove124), (EN.Certificate.SharedKeys.v08373, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove142), (EN.Certificate.SharedKeys.v10427, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove143), (EN.Certificate.SharedKeys.v10651, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove144), (EN.Certificate.SharedKeys.v11495, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove145), (EN.Certificate.SharedKeys.v11037, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove146), (EN.Certificate.SharedKeys.v13847, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove147), (EN.Certificate.SharedKeys.v13979, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove148), (EN.Certificate.SharedKeys.v14340, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove149), (EN.Certificate.SharedKeys.v11140, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove129), (EN.Certificate.SharedKeys.v14691, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove130), (EN.Certificate.SharedKeys.v14763, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove222), (EN.Certificate.SharedKeys.v15140, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v11812, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove137), (EN.Certificate.SharedKeys.v15465, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove138), (EN.Certificate.SharedKeys.v15503, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove225), (EN.Certificate.SharedKeys.v15646, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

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
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03127 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-998597) 33554432, #[(⟨5, 254, 1, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 1, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1751, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 4, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03130, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove124), (EN.Certificate.SharedKeys.v08447, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove228), (EN.Certificate.SharedKeys.v10483, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove152), (EN.Certificate.SharedKeys.v10714, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove155), (EN.Certificate.SharedKeys.v11539, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove153), (EN.Certificate.SharedKeys.v11037, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove146), (EN.Certificate.SharedKeys.v13847, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove147), (EN.Certificate.SharedKeys.v13979, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove148), (EN.Certificate.SharedKeys.v14340, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove149), (EN.Certificate.SharedKeys.v11221, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove133), (EN.Certificate.SharedKeys.v14737, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove134), (EN.Certificate.SharedKeys.v14865, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove135), (EN.Certificate.SharedKeys.v15205, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove227), (EN.Certificate.SharedKeys.v11812, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove137), (EN.Certificate.SharedKeys.v15465, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove138), (EN.Certificate.SharedKeys.v15503, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove225), (EN.Certificate.SharedKeys.v15646, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03127 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-668725) 67108864, #[(⟨5, 254, 1, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6654, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03142, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove124), (EN.Certificate.SharedKeys.v06670, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove150), (EN.Certificate.SharedKeys.v08080, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove151), (EN.Certificate.SharedKeys.v10427, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove143), (EN.Certificate.SharedKeys.v11495, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove145), (EN.Certificate.SharedKeys.v10483, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove152), (EN.Certificate.SharedKeys.v11539, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove153), (EN.Certificate.SharedKeys.v13847, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove147), (EN.Certificate.SharedKeys.v14340, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove149), (EN.Certificate.SharedKeys.v12841, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove126), (EN.Certificate.SharedKeys.v14499, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove226), (EN.Certificate.SharedKeys.v14691, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove130), (EN.Certificate.SharedKeys.v15140, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v14737, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove134), (EN.Certificate.SharedKeys.v15205, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove227), (EN.Certificate.SharedKeys.v15465, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove138), (EN.Certificate.SharedKeys.v15646, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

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
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03127 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2872311) 67108864, #[(⟨5, 254, 1, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 1, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 766, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 4, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6654, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03137, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove124), (EN.Certificate.SharedKeys.v06781, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove154), (EN.Certificate.SharedKeys.v08080, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove151), (EN.Certificate.SharedKeys.v10651, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove144), (EN.Certificate.SharedKeys.v11495, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove145), (EN.Certificate.SharedKeys.v10714, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove155), (EN.Certificate.SharedKeys.v11539, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove153), (EN.Certificate.SharedKeys.v13979, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove148), (EN.Certificate.SharedKeys.v14340, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove149), (EN.Certificate.SharedKeys.v12977, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove127), (EN.Certificate.SharedKeys.v14499, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove226), (EN.Certificate.SharedKeys.v14763, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove222), (EN.Certificate.SharedKeys.v15140, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v14865, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove135), (EN.Certificate.SharedKeys.v15205, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove227), (EN.Certificate.SharedKeys.v15503, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove225), (EN.Certificate.SharedKeys.v15646, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09111 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1114977) 33554432, #[(⟨6, 1788, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09117, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v17855, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove157), (EN.Certificate.SharedKeys.v19731, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove158), (EN.Certificate.SharedKeys.v19734, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove159), (EN.Certificate.SharedKeys.v21030, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove160), (EN.Certificate.SharedKeys.v22920, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove161), (EN.Certificate.SharedKeys.v27056, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v27060, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove163), (EN.Certificate.SharedKeys.v31155, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v22930, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove165), (EN.Certificate.SharedKeys.v27068, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove166), (EN.Certificate.SharedKeys.v27072, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove167), (EN.Certificate.SharedKeys.v31163, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v30460, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v36867, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v36872, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38041, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v34787, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove173), (EN.Certificate.SharedKeys.v35269, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v35271, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove175), (EN.Certificate.SharedKeys.v36015, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v38461, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39208, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39210, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39960, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v38469, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove181), (EN.Certificate.SharedKeys.v39219, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39221, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39969, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v40353, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40449, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40451, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40539, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09111 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-823149) 16777216, #[(⟨6, 1788, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09116, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v18868, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove190), (EN.Certificate.SharedKeys.v19731, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove158), (EN.Certificate.SharedKeys.v20935, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove191), (EN.Certificate.SharedKeys.v21030, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove160), (EN.Certificate.SharedKeys.v26600, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove192), (EN.Certificate.SharedKeys.v27056, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v30979, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove193), (EN.Certificate.SharedKeys.v31155, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v26611, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove194), (EN.Certificate.SharedKeys.v27068, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove166), (EN.Certificate.SharedKeys.v30988, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove195), (EN.Certificate.SharedKeys.v31163, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v35139, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove196), (EN.Certificate.SharedKeys.v36867, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v38014, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38041, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v34943, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove198), (EN.Certificate.SharedKeys.v35269, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v35891, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove199), (EN.Certificate.SharedKeys.v36015, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v39130, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39208, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39899, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39960, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v39141, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove202), (EN.Certificate.SharedKeys.v39219, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39908, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v39969, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v40394, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40449, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40493, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40539, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09111 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1998931) 67108864, #[(⟨6, 1788, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7086, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09115, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v18880, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove229), (EN.Certificate.SharedKeys.v19734, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove159), (EN.Certificate.SharedKeys.v20935, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove191), (EN.Certificate.SharedKeys.v21030, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove160), (EN.Certificate.SharedKeys.v26604, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove207), (EN.Certificate.SharedKeys.v27060, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove163), (EN.Certificate.SharedKeys.v30979, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove193), (EN.Certificate.SharedKeys.v31155, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v26615, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove215), (EN.Certificate.SharedKeys.v27072, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove167), (EN.Certificate.SharedKeys.v30988, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove195), (EN.Certificate.SharedKeys.v31163, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v35147, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove209), (EN.Certificate.SharedKeys.v36872, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38014, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38041, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v34954, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove219), (EN.Certificate.SharedKeys.v35271, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove175), (EN.Certificate.SharedKeys.v35891, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove199), (EN.Certificate.SharedKeys.v36015, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v39132, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove211), (EN.Certificate.SharedKeys.v39210, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39899, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39960, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v39143, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove217), (EN.Certificate.SharedKeys.v39221, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39908, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v39969, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v40396, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40451, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40493, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40539, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09111 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1618255) 33554432, #[(⟨6, 1788, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39533, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09114, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v21928, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove206), (EN.Certificate.SharedKeys.v22920, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove161), (EN.Certificate.SharedKeys.v26600, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove192), (EN.Certificate.SharedKeys.v27056, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v26604, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove207), (EN.Certificate.SharedKeys.v27060, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove163), (EN.Certificate.SharedKeys.v30979, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove193), (EN.Certificate.SharedKeys.v31155, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v25311, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove208), (EN.Certificate.SharedKeys.v30460, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v35139, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove196), (EN.Certificate.SharedKeys.v36867, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v35147, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove209), (EN.Certificate.SharedKeys.v36872, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38014, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38041, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v32333, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove210), (EN.Certificate.SharedKeys.v38461, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39130, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39208, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39132, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove211), (EN.Certificate.SharedKeys.v39210, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39899, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39960, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v35457, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove212), (EN.Certificate.SharedKeys.v40353, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40394, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40449, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40396, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40451, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40493, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40539, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09111 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1294693) 33554432, #[(⟨6, 1788, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09113, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v21949, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove214), (EN.Certificate.SharedKeys.v22930, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove165), (EN.Certificate.SharedKeys.v26611, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove194), (EN.Certificate.SharedKeys.v27068, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove166), (EN.Certificate.SharedKeys.v26615, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove215), (EN.Certificate.SharedKeys.v27072, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove167), (EN.Certificate.SharedKeys.v30988, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove195), (EN.Certificate.SharedKeys.v31163, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v25311, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove208), (EN.Certificate.SharedKeys.v30460, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v35139, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove196), (EN.Certificate.SharedKeys.v36867, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v35147, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove209), (EN.Certificate.SharedKeys.v36872, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38014, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38041, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v32365, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove216), (EN.Certificate.SharedKeys.v38469, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove181), (EN.Certificate.SharedKeys.v39141, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove202), (EN.Certificate.SharedKeys.v39219, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39143, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove217), (EN.Certificate.SharedKeys.v39221, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39908, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v39969, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v35457, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove212), (EN.Certificate.SharedKeys.v40353, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40394, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40449, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40396, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40451, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40493, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40539, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09111 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1719941) 67108864, #[(⟨6, 1788, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48048, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09112, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v30408, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove218), (EN.Certificate.SharedKeys.v34787, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove173), (EN.Certificate.SharedKeys.v34943, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove198), (EN.Certificate.SharedKeys.v35269, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v34954, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove219), (EN.Certificate.SharedKeys.v35271, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove175), (EN.Certificate.SharedKeys.v35891, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove199), (EN.Certificate.SharedKeys.v36015, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v32333, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove210), (EN.Certificate.SharedKeys.v38461, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39130, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39208, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39132, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove211), (EN.Certificate.SharedKeys.v39210, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39899, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39960, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v32365, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove216), (EN.Certificate.SharedKeys.v38469, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove181), (EN.Certificate.SharedKeys.v39141, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove202), (EN.Certificate.SharedKeys.v39219, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39143, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove217), (EN.Certificate.SharedKeys.v39221, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39908, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v39969, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v35457, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove212), (EN.Certificate.SharedKeys.v40353, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40394, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40449, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40396, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40451, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40493, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40539, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03177 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3690777) 67108864, #[(⟨5, 254, 1, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 1, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1788, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 2, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03178, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove124), (EN.Certificate.SharedKeys.v09124, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove230), (EN.Certificate.SharedKeys.v12899, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove126), (EN.Certificate.SharedKeys.v12866, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove127), (EN.Certificate.SharedKeys.v14514, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove226), (EN.Certificate.SharedKeys.v11147, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove129), (EN.Certificate.SharedKeys.v14711, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove130), (EN.Certificate.SharedKeys.v14743, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove131), (EN.Certificate.SharedKeys.v15164, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v11228, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove231), (EN.Certificate.SharedKeys.v14840, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove134), (EN.Certificate.SharedKeys.v14769, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove135), (EN.Certificate.SharedKeys.v15216, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove227), (EN.Certificate.SharedKeys.v11819, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove137), (EN.Certificate.SharedKeys.v15482, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove138), (EN.Certificate.SharedKeys.v15497, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove139), (EN.Certificate.SharedKeys.v15664, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03177 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-43675) 1048576, #[(⟨5, 254, 1, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 1, 6, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1751, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03183, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove124), (EN.Certificate.SharedKeys.v08387, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove142), (EN.Certificate.SharedKeys.v10469, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove143), (EN.Certificate.SharedKeys.v10546, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove144), (EN.Certificate.SharedKeys.v11513, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove145), (EN.Certificate.SharedKeys.v11044, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove146), (EN.Certificate.SharedKeys.v13868, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove147), (EN.Certificate.SharedKeys.v13940, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove148), (EN.Certificate.SharedKeys.v14356, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove149), (EN.Certificate.SharedKeys.v11147, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove129), (EN.Certificate.SharedKeys.v14711, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove130), (EN.Certificate.SharedKeys.v14743, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove131), (EN.Certificate.SharedKeys.v15164, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v11819, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove137), (EN.Certificate.SharedKeys.v15482, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove138), (EN.Certificate.SharedKeys.v15497, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove139), (EN.Certificate.SharedKeys.v15664, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11040
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11056

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03177 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3278859) 67108864, #[(⟨5, 254, 1, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 1, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1751, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03180, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove124), (EN.Certificate.SharedKeys.v08460, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove228), (EN.Certificate.SharedKeys.v10525, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove152), (EN.Certificate.SharedKeys.v10567, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove155), (EN.Certificate.SharedKeys.v11557, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove153), (EN.Certificate.SharedKeys.v11044, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove146), (EN.Certificate.SharedKeys.v13868, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove147), (EN.Certificate.SharedKeys.v13940, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove148), (EN.Certificate.SharedKeys.v14356, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove149), (EN.Certificate.SharedKeys.v11228, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove231), (EN.Certificate.SharedKeys.v14840, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove134), (EN.Certificate.SharedKeys.v14769, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove135), (EN.Certificate.SharedKeys.v15216, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove227), (EN.Certificate.SharedKeys.v11819, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove137), (EN.Certificate.SharedKeys.v15482, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove138), (EN.Certificate.SharedKeys.v15497, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove139), (EN.Certificate.SharedKeys.v15664, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03177 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1170229) 16777216, #[(⟨5, 254, 1, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 1, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 766, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6654, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03187, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove124), (EN.Certificate.SharedKeys.v06724, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove154), (EN.Certificate.SharedKeys.v08096, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove151), (EN.Certificate.SharedKeys.v10546, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove144), (EN.Certificate.SharedKeys.v11513, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove145), (EN.Certificate.SharedKeys.v10567, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove155), (EN.Certificate.SharedKeys.v11557, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove153), (EN.Certificate.SharedKeys.v13940, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove148), (EN.Certificate.SharedKeys.v14356, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove149), (EN.Certificate.SharedKeys.v12866, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove127), (EN.Certificate.SharedKeys.v14514, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove226), (EN.Certificate.SharedKeys.v14743, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove131), (EN.Certificate.SharedKeys.v15164, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v14769, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove135), (EN.Certificate.SharedKeys.v15216, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove227), (EN.Certificate.SharedKeys.v15497, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove139), (EN.Certificate.SharedKeys.v15664, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03177 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1398171) 67108864, #[(⟨5, 254, 1, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 1, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6654, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03192, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove124), (EN.Certificate.SharedKeys.v06698, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove150), (EN.Certificate.SharedKeys.v08096, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove151), (EN.Certificate.SharedKeys.v10469, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove143), (EN.Certificate.SharedKeys.v11513, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove145), (EN.Certificate.SharedKeys.v10525, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove152), (EN.Certificate.SharedKeys.v11557, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove153), (EN.Certificate.SharedKeys.v13868, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove147), (EN.Certificate.SharedKeys.v14356, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove149), (EN.Certificate.SharedKeys.v12899, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove126), (EN.Certificate.SharedKeys.v14514, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove226), (EN.Certificate.SharedKeys.v14711, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove130), (EN.Certificate.SharedKeys.v15164, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v14840, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove134), (EN.Certificate.SharedKeys.v15216, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove227), (EN.Certificate.SharedKeys.v15482, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove138), (EN.Certificate.SharedKeys.v15664, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09118 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-880939) 33554432, #[(⟨6, 1788, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09124, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v17856, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove157), (EN.Certificate.SharedKeys.v19732, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove158), (EN.Certificate.SharedKeys.v19735, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove159), (EN.Certificate.SharedKeys.v21031, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove160), (EN.Certificate.SharedKeys.v22923, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove161), (EN.Certificate.SharedKeys.v27058, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v27062, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove163), (EN.Certificate.SharedKeys.v31157, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v22927, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove165), (EN.Certificate.SharedKeys.v27066, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove166), (EN.Certificate.SharedKeys.v27070, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove167), (EN.Certificate.SharedKeys.v31162, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v30462, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v36868, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v36874, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38042, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v34788, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove173), (EN.Certificate.SharedKeys.v35270, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v35272, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove175), (EN.Certificate.SharedKeys.v36016, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v38462, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39209, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39211, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39961, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v38468, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove181), (EN.Certificate.SharedKeys.v39218, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39220, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39968, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v40354, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40450, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40452, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40540, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09118 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-5024727) 67108864, #[(⟨6, 1788, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09123, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v18869, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove232), (EN.Certificate.SharedKeys.v19732, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove158), (EN.Certificate.SharedKeys.v20936, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove191), (EN.Certificate.SharedKeys.v21031, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove160), (EN.Certificate.SharedKeys.v26602, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove192), (EN.Certificate.SharedKeys.v27058, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v30981, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove193), (EN.Certificate.SharedKeys.v31157, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v26609, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove194), (EN.Certificate.SharedKeys.v27066, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove166), (EN.Certificate.SharedKeys.v30986, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove195), (EN.Certificate.SharedKeys.v31162, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v35142, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove233), (EN.Certificate.SharedKeys.v36868, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v38015, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38042, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v34944, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove234), (EN.Certificate.SharedKeys.v35270, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v35892, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove199), (EN.Certificate.SharedKeys.v36016, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v39131, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39209, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39900, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39961, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v39140, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove202), (EN.Certificate.SharedKeys.v39218, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39907, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v39968, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v40395, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40450, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40494, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40540, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09118 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-4532333) 67108864, #[(⟨6, 1788, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7086, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09122, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v18881, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove229), (EN.Certificate.SharedKeys.v19735, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove159), (EN.Certificate.SharedKeys.v20936, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove191), (EN.Certificate.SharedKeys.v21031, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove160), (EN.Certificate.SharedKeys.v26606, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove207), (EN.Certificate.SharedKeys.v27062, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove163), (EN.Certificate.SharedKeys.v30981, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove193), (EN.Certificate.SharedKeys.v31157, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v26613, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove215), (EN.Certificate.SharedKeys.v27070, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove167), (EN.Certificate.SharedKeys.v30986, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove195), (EN.Certificate.SharedKeys.v31162, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v35149, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove209), (EN.Certificate.SharedKeys.v36874, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38015, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38042, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v34955, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove219), (EN.Certificate.SharedKeys.v35272, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove175), (EN.Certificate.SharedKeys.v35892, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove199), (EN.Certificate.SharedKeys.v36016, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v39133, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove211), (EN.Certificate.SharedKeys.v39211, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39900, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39961, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v39142, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove217), (EN.Certificate.SharedKeys.v39220, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39907, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v39968, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v40397, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40452, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40494, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40540, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09118 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3940759) 67108864, #[(⟨6, 1788, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39533, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09121, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v21932, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove206), (EN.Certificate.SharedKeys.v22923, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove161), (EN.Certificate.SharedKeys.v26602, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove192), (EN.Certificate.SharedKeys.v27058, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v26606, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove207), (EN.Certificate.SharedKeys.v27062, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove163), (EN.Certificate.SharedKeys.v30981, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove193), (EN.Certificate.SharedKeys.v31157, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v25314, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove208), (EN.Certificate.SharedKeys.v30462, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v35142, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove233), (EN.Certificate.SharedKeys.v36868, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v35149, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove209), (EN.Certificate.SharedKeys.v36874, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38015, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38042, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v32345, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove210), (EN.Certificate.SharedKeys.v38462, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39131, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39209, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39133, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove211), (EN.Certificate.SharedKeys.v39211, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39900, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39961, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v35460, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove235), (EN.Certificate.SharedKeys.v40354, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40395, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40450, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40397, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40452, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40494, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40540, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09118 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-378233) 4194304, #[(⟨6, 1788, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09120, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v21937, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove214), (EN.Certificate.SharedKeys.v22927, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove165), (EN.Certificate.SharedKeys.v26609, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove194), (EN.Certificate.SharedKeys.v27066, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove166), (EN.Certificate.SharedKeys.v26613, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove215), (EN.Certificate.SharedKeys.v27070, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove167), (EN.Certificate.SharedKeys.v30986, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove195), (EN.Certificate.SharedKeys.v31162, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v25314, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove208), (EN.Certificate.SharedKeys.v30462, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v35142, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove233), (EN.Certificate.SharedKeys.v36868, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v35149, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove209), (EN.Certificate.SharedKeys.v36874, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38015, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38042, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v32339, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove216), (EN.Certificate.SharedKeys.v38468, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove181), (EN.Certificate.SharedKeys.v39140, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove202), (EN.Certificate.SharedKeys.v39218, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39142, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove217), (EN.Certificate.SharedKeys.v39220, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39907, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v39968, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v35460, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove235), (EN.Certificate.SharedKeys.v40354, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40395, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40450, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40397, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40452, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40494, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40540, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09118 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-8827877) 67108864, #[(⟨6, 1788, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48048, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09119, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v30411, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove236), (EN.Certificate.SharedKeys.v34788, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove173), (EN.Certificate.SharedKeys.v34944, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove234), (EN.Certificate.SharedKeys.v35270, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v34955, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove219), (EN.Certificate.SharedKeys.v35272, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove175), (EN.Certificate.SharedKeys.v35892, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove199), (EN.Certificate.SharedKeys.v36016, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v32345, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove210), (EN.Certificate.SharedKeys.v38462, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39131, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39209, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39133, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove211), (EN.Certificate.SharedKeys.v39211, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39900, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39961, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v32339, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove216), (EN.Certificate.SharedKeys.v38468, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove181), (EN.Certificate.SharedKeys.v39140, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove202), (EN.Certificate.SharedKeys.v39218, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39142, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove217), (EN.Certificate.SharedKeys.v39220, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39907, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v39968, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v35460, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove235), (EN.Certificate.SharedKeys.v40354, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40395, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40450, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40397, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40452, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40494, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40540, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09125 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1832639) 33554432, #[(⟨6, 1788, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15356, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48124, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48051, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113657, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61180, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 114169, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114489, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114495, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09129, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v17857, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove157), (EN.Certificate.SharedKeys.v19742, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove158), (EN.Certificate.SharedKeys.v19742, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove159), (EN.Certificate.SharedKeys.v21032, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove160), (EN.Certificate.SharedKeys.v22937, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove161), (EN.Certificate.SharedKeys.v27082, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v27082, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove163), (EN.Certificate.SharedKeys.v31165, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v22937, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove165), (EN.Certificate.SharedKeys.v27082, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove166), (EN.Certificate.SharedKeys.v27082, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove167), (EN.Certificate.SharedKeys.v31165, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v30470, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v36882, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v36882, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38043, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v34778, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove173), (EN.Certificate.SharedKeys.v35258, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v35258, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove175), (EN.Certificate.SharedKeys.v36005, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v38470, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39222, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39222, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39970, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v38470, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove181), (EN.Certificate.SharedKeys.v39222, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39222, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39970, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v40355, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40453, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40453, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40541, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09125 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1343793) 33554432, #[(⟨6, 1788, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7086, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59126, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114490, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09128, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove189), (EN.Certificate.SharedKeys.v18882, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove190), (EN.Certificate.SharedKeys.v19742, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove158), (EN.Certificate.SharedKeys.v20938, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove191), (EN.Certificate.SharedKeys.v21032, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove160), (EN.Certificate.SharedKeys.v26616, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove192), (EN.Certificate.SharedKeys.v27082, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v30990, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove193), (EN.Certificate.SharedKeys.v31165, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v26616, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove194), (EN.Certificate.SharedKeys.v27082, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove166), (EN.Certificate.SharedKeys.v30990, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove195), (EN.Certificate.SharedKeys.v31165, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v35162, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove196), (EN.Certificate.SharedKeys.v36882, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v38016, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38043, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v34948, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove198), (EN.Certificate.SharedKeys.v35258, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v35881, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove199), (EN.Certificate.SharedKeys.v36005, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v39144, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39222, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39909, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39970, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v39144, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove202), (EN.Certificate.SharedKeys.v39222, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39909, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v39970, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v40398, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40453, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40495, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40541, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1343793) 33554432, #[(⟨6, 1788, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7086, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15356, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59126, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114490, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09125 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-7042871) 67108864, #[(⟨6, 1788, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111598, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113656, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09127, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove221), (EN.Certificate.SharedKeys.v21951, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove206), (EN.Certificate.SharedKeys.v22937, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove161), (EN.Certificate.SharedKeys.v26616, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove192), (EN.Certificate.SharedKeys.v27082, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v26616, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove207), (EN.Certificate.SharedKeys.v27082, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove163), (EN.Certificate.SharedKeys.v30990, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove193), (EN.Certificate.SharedKeys.v31165, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v25330, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove208), (EN.Certificate.SharedKeys.v30470, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v35162, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove196), (EN.Certificate.SharedKeys.v36882, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v35162, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove209), (EN.Certificate.SharedKeys.v36882, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38016, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove197), (EN.Certificate.SharedKeys.v38043, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v32354, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove210), (EN.Certificate.SharedKeys.v38470, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39144, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39222, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39144, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove211), (EN.Certificate.SharedKeys.v39222, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39909, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39970, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v35470, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove212), (EN.Certificate.SharedKeys.v40355, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40398, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40453, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40398, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40453, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40495, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40541, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-7042871) 67108864, #[(⟨6, 1788, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111598, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113656, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114168, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09125 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-4095173) 67108864, #[(⟨6, 1788, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48048, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59132, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61176, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113977, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114040, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 114041, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 114168, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59324, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09126, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v30397, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove218), (EN.Certificate.SharedKeys.v34778, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove173), (EN.Certificate.SharedKeys.v34948, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove198), (EN.Certificate.SharedKeys.v35258, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v34948, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove219), (EN.Certificate.SharedKeys.v35258, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove175), (EN.Certificate.SharedKeys.v35881, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove199), (EN.Certificate.SharedKeys.v36005, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v32354, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove210), (EN.Certificate.SharedKeys.v38470, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39144, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove200), (EN.Certificate.SharedKeys.v39222, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39144, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove211), (EN.Certificate.SharedKeys.v39222, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39909, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove201), (EN.Certificate.SharedKeys.v39970, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v32354, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove216), (EN.Certificate.SharedKeys.v38470, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove181), (EN.Certificate.SharedKeys.v39144, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove202), (EN.Certificate.SharedKeys.v39222, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39144, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove217), (EN.Certificate.SharedKeys.v39222, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39909, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove203), (EN.Certificate.SharedKeys.v39970, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v35470, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove212), (EN.Certificate.SharedKeys.v40355, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40398, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove204), (EN.Certificate.SharedKeys.v40453, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40398, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove213), (EN.Certificate.SharedKeys.v40453, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40495, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove205), (EN.Certificate.SharedKeys.v40541, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09130 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-374345) 33554432, #[(⟨6, 1788, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1788, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15356, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48124, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48051, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113657, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59004, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61180, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114041, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 114169, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114489, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114495, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09134, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove156), (EN.Certificate.SharedKeys.v17859, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove157), (EN.Certificate.SharedKeys.v19743, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove158), (EN.Certificate.SharedKeys.v19743, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove159), (EN.Certificate.SharedKeys.v21033, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove160), (EN.Certificate.SharedKeys.v22940, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove161), (EN.Certificate.SharedKeys.v27084, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove162), (EN.Certificate.SharedKeys.v27084, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove163), (EN.Certificate.SharedKeys.v31166, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove164), (EN.Certificate.SharedKeys.v22940, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove165), (EN.Certificate.SharedKeys.v27084, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove166), (EN.Certificate.SharedKeys.v27084, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove167), (EN.Certificate.SharedKeys.v31166, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove168), (EN.Certificate.SharedKeys.v30473, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove169), (EN.Certificate.SharedKeys.v36885, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove170), (EN.Certificate.SharedKeys.v36885, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove171), (EN.Certificate.SharedKeys.v38046, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove172), (EN.Certificate.SharedKeys.v34781, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove173), (EN.Certificate.SharedKeys.v35260, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove174), (EN.Certificate.SharedKeys.v35260, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove175), (EN.Certificate.SharedKeys.v36007, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove176), (EN.Certificate.SharedKeys.v38473, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove177), (EN.Certificate.SharedKeys.v39226, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove178), (EN.Certificate.SharedKeys.v39226, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove179), (EN.Certificate.SharedKeys.v39974, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove180), (EN.Certificate.SharedKeys.v38473, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove181), (EN.Certificate.SharedKeys.v39226, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove182), (EN.Certificate.SharedKeys.v39226, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove183), (EN.Certificate.SharedKeys.v39974, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove184), (EN.Certificate.SharedKeys.v40357, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove185), (EN.Certificate.SharedKeys.v40454, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove186), (EN.Certificate.SharedKeys.v40454, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove187), (EN.Certificate.SharedKeys.v40542, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove188)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11056
end
