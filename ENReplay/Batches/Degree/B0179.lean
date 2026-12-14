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
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayCompact.Counts6Part019
public import EN.Certificate.ReplayDegreeMaskMoves.Rows11328
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P007
public import ENReplay.Keys.P018
public import ENReplay.Keys.P022
public import ENReplay.Keys.P026
public import ENReplay.Keys.P028
public import ENReplay.Keys.P031
public import ENReplay.Keys.P034
public import ENReplay.Keys.P036
public import ENReplay.Keys.P039
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P050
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

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows11456

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03657 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-71757) 16777216, #[(⟨5, 511, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 511, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7167, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8159, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03663, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove133), (EN.Certificate.SharedKeys.v09367, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v11614, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove135), (EN.Certificate.SharedKeys.v11615, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove151), (EN.Certificate.SharedKeys.v11910, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove137), (EN.Certificate.SharedKeys.v14112, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove152), (EN.Certificate.SharedKeys.v15268, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove139), (EN.Certificate.SharedKeys.v15269, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove153), (EN.Certificate.SharedKeys.v15707, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove141), (EN.Certificate.SharedKeys.v14112, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove154), (EN.Certificate.SharedKeys.v15268, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove143), (EN.Certificate.SharedKeys.v15269, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove155), (EN.Certificate.SharedKeys.v15707, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove145), (EN.Certificate.SharedKeys.v15573, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove156), (EN.Certificate.SharedKeys.v15825, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove228), (EN.Certificate.SharedKeys.v15826, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove157), (EN.Certificate.SharedKeys.v15894, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03657 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-68193) 33554432, #[(⟨5, 511, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 511, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7167, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8159, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03660, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove133), (EN.Certificate.SharedKeys.v09385, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove134), (EN.Certificate.SharedKeys.v11614, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove135), (EN.Certificate.SharedKeys.v11659, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove136), (EN.Certificate.SharedKeys.v11910, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove137), (EN.Certificate.SharedKeys.v14153, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove138), (EN.Certificate.SharedKeys.v15268, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove139), (EN.Certificate.SharedKeys.v15319, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove140), (EN.Certificate.SharedKeys.v15707, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove141), (EN.Certificate.SharedKeys.v14153, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove142), (EN.Certificate.SharedKeys.v15268, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove143), (EN.Certificate.SharedKeys.v15319, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove144), (EN.Certificate.SharedKeys.v15707, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove145), (EN.Certificate.SharedKeys.v15605, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove146), (EN.Certificate.SharedKeys.v15825, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove228), (EN.Certificate.SharedKeys.v15852, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove148), (EN.Certificate.SharedKeys.v15894, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03657 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-95695) 16777216, #[(⟨5, 511, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 511, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 5879, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6142, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03658, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove162), (EN.Certificate.SharedKeys.v12207, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove163), (EN.Certificate.SharedKeys.v14112, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove152), (EN.Certificate.SharedKeys.v14153, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove138), (EN.Certificate.SharedKeys.v15268, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove139), (EN.Certificate.SharedKeys.v14156, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove159), (EN.Certificate.SharedKeys.v15269, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove153), (EN.Certificate.SharedKeys.v15319, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove140), (EN.Certificate.SharedKeys.v15707, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove141), (EN.Certificate.SharedKeys.v14396, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove164), (EN.Certificate.SharedKeys.v15573, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove156), (EN.Certificate.SharedKeys.v15605, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove146), (EN.Certificate.SharedKeys.v15825, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove228), (EN.Certificate.SharedKeys.v15608, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove161), (EN.Certificate.SharedKeys.v15826, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove157), (EN.Certificate.SharedKeys.v15852, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove148), (EN.Certificate.SharedKeys.v15894, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-95695) 16777216, #[(⟨5, 511, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 511, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 5879, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6142, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09382 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-330491) 33554432, #[(⟨6, 1791, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114495, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09387, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v17899, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove165), (EN.Certificate.SharedKeys.v19849, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove166), (EN.Certificate.SharedKeys.v19857, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove167), (EN.Certificate.SharedKeys.v21072, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove168), (EN.Certificate.SharedKeys.v23135, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove169), (EN.Certificate.SharedKeys.v27243, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove170), (EN.Certificate.SharedKeys.v27252, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove171), (EN.Certificate.SharedKeys.v31251, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (EN.Certificate.SharedKeys.v23135, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove173), (EN.Certificate.SharedKeys.v27243, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove174), (EN.Certificate.SharedKeys.v27252, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove175), (EN.Certificate.SharedKeys.v31251, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove176), (EN.Certificate.SharedKeys.v30727, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove177), (EN.Certificate.SharedKeys.v36987, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove230), (EN.Certificate.SharedKeys.v36993, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove179), (EN.Certificate.SharedKeys.v38110, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v34838, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove181), (EN.Certificate.SharedKeys.v35399, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove182), (EN.Certificate.SharedKeys.v35408, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove183), (EN.Certificate.SharedKeys.v36099, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (EN.Certificate.SharedKeys.v38678, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove185), (EN.Certificate.SharedKeys.v39718, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v39730, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (EN.Certificate.SharedKeys.v40285, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v38678, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove189), (EN.Certificate.SharedKeys.v39718, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (EN.Certificate.SharedKeys.v39730, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove191), (EN.Certificate.SharedKeys.v40285, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40518, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove193), (EN.Certificate.SharedKeys.v40776, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40785, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40878, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09382 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-52849) 8388608, #[(⟨6, 1791, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114558, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09386, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v19356, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove240), (EN.Certificate.SharedKeys.v19849, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove166), (EN.Certificate.SharedKeys.v20999, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove198), (EN.Certificate.SharedKeys.v21072, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove168), (EN.Certificate.SharedKeys.v26911, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove199), (EN.Certificate.SharedKeys.v27243, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove170), (EN.Certificate.SharedKeys.v31100, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove200), (EN.Certificate.SharedKeys.v31251, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (EN.Certificate.SharedKeys.v26911, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove201), (EN.Certificate.SharedKeys.v27243, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove174), (EN.Certificate.SharedKeys.v31100, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove202), (EN.Certificate.SharedKeys.v31251, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove176), (EN.Certificate.SharedKeys.v36914, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove203), (EN.Certificate.SharedKeys.v36987, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove230), (EN.Certificate.SharedKeys.v38069, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove204), (EN.Certificate.SharedKeys.v38110, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v35220, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove241), (EN.Certificate.SharedKeys.v35399, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove182), (EN.Certificate.SharedKeys.v35964, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove206), (EN.Certificate.SharedKeys.v36099, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (EN.Certificate.SharedKeys.v39613, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove207), (EN.Certificate.SharedKeys.v39718, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v40209, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (EN.Certificate.SharedKeys.v40285, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v39613, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove209), (EN.Certificate.SharedKeys.v39718, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (EN.Certificate.SharedKeys.v40209, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove210), (EN.Certificate.SharedKeys.v40285, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40700, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove211), (EN.Certificate.SharedKeys.v40776, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40842, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40878, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09382 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-246305) 67108864, #[(⟨6, 1791, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7151, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114558, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09385, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v19363, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove213), (EN.Certificate.SharedKeys.v19857, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove167), (EN.Certificate.SharedKeys.v20999, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove198), (EN.Certificate.SharedKeys.v21072, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove168), (EN.Certificate.SharedKeys.v26932, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove214), (EN.Certificate.SharedKeys.v27252, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove171), (EN.Certificate.SharedKeys.v31100, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove200), (EN.Certificate.SharedKeys.v31251, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (EN.Certificate.SharedKeys.v26932, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove215), (EN.Certificate.SharedKeys.v27252, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove175), (EN.Certificate.SharedKeys.v31100, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove202), (EN.Certificate.SharedKeys.v31251, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove176), (EN.Certificate.SharedKeys.v36933, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove216), (EN.Certificate.SharedKeys.v36993, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove179), (EN.Certificate.SharedKeys.v38069, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove204), (EN.Certificate.SharedKeys.v38110, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v35228, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove217), (EN.Certificate.SharedKeys.v35408, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove183), (EN.Certificate.SharedKeys.v35964, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove206), (EN.Certificate.SharedKeys.v36099, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (EN.Certificate.SharedKeys.v39625, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove218), (EN.Certificate.SharedKeys.v39730, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (EN.Certificate.SharedKeys.v40209, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (EN.Certificate.SharedKeys.v40285, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v39625, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove219), (EN.Certificate.SharedKeys.v39730, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove191), (EN.Certificate.SharedKeys.v40209, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove210), (EN.Certificate.SharedKeys.v40285, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40709, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove220), (EN.Certificate.SharedKeys.v40785, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40842, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40878, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09382 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (10807) 67108864, #[(⟨6, 1791, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39663, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09384, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove221), (EN.Certificate.SharedKeys.v22627, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove222), (EN.Certificate.SharedKeys.v23135, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove169), (EN.Certificate.SharedKeys.v26911, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove199), (EN.Certificate.SharedKeys.v27243, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove170), (EN.Certificate.SharedKeys.v26932, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove214), (EN.Certificate.SharedKeys.v27252, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove171), (EN.Certificate.SharedKeys.v31100, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove200), (EN.Certificate.SharedKeys.v31251, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (EN.Certificate.SharedKeys.v30381, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove223), (EN.Certificate.SharedKeys.v30727, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove177), (EN.Certificate.SharedKeys.v36914, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove203), (EN.Certificate.SharedKeys.v36987, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove230), (EN.Certificate.SharedKeys.v36933, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove216), (EN.Certificate.SharedKeys.v36993, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove179), (EN.Certificate.SharedKeys.v38069, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove204), (EN.Certificate.SharedKeys.v38110, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v38617, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove224), (EN.Certificate.SharedKeys.v38678, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove185), (EN.Certificate.SharedKeys.v39613, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove207), (EN.Certificate.SharedKeys.v39718, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v39625, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove218), (EN.Certificate.SharedKeys.v39730, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (EN.Certificate.SharedKeys.v40209, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (EN.Certificate.SharedKeys.v40285, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v40472, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove225), (EN.Certificate.SharedKeys.v40518, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove193), (EN.Certificate.SharedKeys.v40700, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove211), (EN.Certificate.SharedKeys.v40776, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40709, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove220), (EN.Certificate.SharedKeys.v40785, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40842, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40878, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (10807) 67108864, #[(⟨6, 1791, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39663, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09382 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-930017) 67108864, #[(⟨6, 1791, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58999, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113983, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114046, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114046, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09383, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v34754, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove226), (EN.Certificate.SharedKeys.v34838, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove181), (EN.Certificate.SharedKeys.v35220, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove241), (EN.Certificate.SharedKeys.v35399, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove182), (EN.Certificate.SharedKeys.v35228, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove217), (EN.Certificate.SharedKeys.v35408, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove183), (EN.Certificate.SharedKeys.v35964, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove206), (EN.Certificate.SharedKeys.v36099, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (EN.Certificate.SharedKeys.v38617, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove224), (EN.Certificate.SharedKeys.v38678, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove185), (EN.Certificate.SharedKeys.v39613, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove207), (EN.Certificate.SharedKeys.v39718, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v39625, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove218), (EN.Certificate.SharedKeys.v39730, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (EN.Certificate.SharedKeys.v40209, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (EN.Certificate.SharedKeys.v40285, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v38617, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove227), (EN.Certificate.SharedKeys.v38678, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove189), (EN.Certificate.SharedKeys.v39613, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove209), (EN.Certificate.SharedKeys.v39718, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (EN.Certificate.SharedKeys.v39625, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove219), (EN.Certificate.SharedKeys.v39730, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove191), (EN.Certificate.SharedKeys.v40209, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove210), (EN.Certificate.SharedKeys.v40285, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40472, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove225), (EN.Certificate.SharedKeys.v40518, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove193), (EN.Certificate.SharedKeys.v40700, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove211), (EN.Certificate.SharedKeys.v40776, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40709, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove220), (EN.Certificate.SharedKeys.v40785, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40842, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40878, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03675 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1425395) 67108864, #[(⟨5, 511, 0, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03679, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove133), (EN.Certificate.SharedKeys.v09394, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove134), (EN.Certificate.SharedKeys.v11622, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove135), (EN.Certificate.SharedKeys.v11679, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove136), (EN.Certificate.SharedKeys.v11916, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove137), (EN.Certificate.SharedKeys.v14135, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove138), (EN.Certificate.SharedKeys.v15269, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove232), (EN.Certificate.SharedKeys.v15344, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove140), (EN.Certificate.SharedKeys.v15714, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove141), (EN.Certificate.SharedKeys.v14163, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove142), (EN.Certificate.SharedKeys.v15276, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove233), (EN.Certificate.SharedKeys.v15351, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove144), (EN.Certificate.SharedKeys.v15720, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove145), (EN.Certificate.SharedKeys.v15588, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove146), (EN.Certificate.SharedKeys.v15826, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove147), (EN.Certificate.SharedKeys.v15867, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove148), (EN.Certificate.SharedKeys.v15900, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03675 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1052987) 67108864, #[(⟨5, 511, 0, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15871, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03684, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove133), (EN.Certificate.SharedKeys.v09374, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v11622, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove135), (EN.Certificate.SharedKeys.v11646, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove151), (EN.Certificate.SharedKeys.v11916, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove137), (EN.Certificate.SharedKeys.v14061, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove152), (EN.Certificate.SharedKeys.v15269, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove232), (EN.Certificate.SharedKeys.v15297, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove242), (EN.Certificate.SharedKeys.v15714, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove141), (EN.Certificate.SharedKeys.v14119, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove154), (EN.Certificate.SharedKeys.v15276, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove233), (EN.Certificate.SharedKeys.v15311, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove155), (EN.Certificate.SharedKeys.v15720, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove145), (EN.Certificate.SharedKeys.v15523, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove156), (EN.Certificate.SharedKeys.v15826, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove147), (EN.Certificate.SharedKeys.v15845, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove234), (EN.Certificate.SharedKeys.v15900, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03675 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-401227) 33554432, #[(⟨5, 511, 0, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 1791, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03678, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove133), (EN.Certificate.SharedKeys.v09465, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove158), (EN.Certificate.SharedKeys.v11646, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove151), (EN.Certificate.SharedKeys.v11679, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove136), (EN.Certificate.SharedKeys.v11916, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove137), (EN.Certificate.SharedKeys.v14264, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove159), (EN.Certificate.SharedKeys.v15297, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove242), (EN.Certificate.SharedKeys.v15344, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove140), (EN.Certificate.SharedKeys.v15714, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove141), (EN.Certificate.SharedKeys.v14310, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove160), (EN.Certificate.SharedKeys.v15311, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove155), (EN.Certificate.SharedKeys.v15351, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove144), (EN.Certificate.SharedKeys.v15720, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove145), (EN.Certificate.SharedKeys.v15672, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove161), (EN.Certificate.SharedKeys.v15845, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove234), (EN.Certificate.SharedKeys.v15867, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove148), (EN.Certificate.SharedKeys.v15900, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03675 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-27935) 2097152, #[(⟨5, 511, 0, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15871, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03677, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove133), (EN.Certificate.SharedKeys.v12159, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove163), (EN.Certificate.SharedKeys.v14061, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove152), (EN.Certificate.SharedKeys.v14135, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove138), (EN.Certificate.SharedKeys.v15269, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove232), (EN.Certificate.SharedKeys.v14264, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove159), (EN.Certificate.SharedKeys.v15297, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove242), (EN.Certificate.SharedKeys.v15344, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove140), (EN.Certificate.SharedKeys.v15714, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove141), (EN.Certificate.SharedKeys.v14364, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove164), (EN.Certificate.SharedKeys.v15523, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove156), (EN.Certificate.SharedKeys.v15588, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove146), (EN.Certificate.SharedKeys.v15826, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove147), (EN.Certificate.SharedKeys.v15672, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove161), (EN.Certificate.SharedKeys.v15845, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove234), (EN.Certificate.SharedKeys.v15867, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove148), (EN.Certificate.SharedKeys.v15900, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03675 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-406043) 33554432, #[(⟨5, 511, 0, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 5879, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15871, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03676, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove133), (EN.Certificate.SharedKeys.v12214, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove235), (EN.Certificate.SharedKeys.v14119, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove154), (EN.Certificate.SharedKeys.v14163, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove142), (EN.Certificate.SharedKeys.v15276, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove233), (EN.Certificate.SharedKeys.v14310, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove160), (EN.Certificate.SharedKeys.v15311, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove155), (EN.Certificate.SharedKeys.v15351, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove144), (EN.Certificate.SharedKeys.v15720, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove145), (EN.Certificate.SharedKeys.v14364, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove164), (EN.Certificate.SharedKeys.v15523, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove156), (EN.Certificate.SharedKeys.v15588, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove146), (EN.Certificate.SharedKeys.v15826, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove147), (EN.Certificate.SharedKeys.v15672, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove161), (EN.Certificate.SharedKeys.v15845, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove234), (EN.Certificate.SharedKeys.v15867, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove148), (EN.Certificate.SharedKeys.v15900, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09388 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-269479) 67108864, #[(⟨6, 1791, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09394, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v17900, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove165), (EN.Certificate.SharedKeys.v19850, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove166), (EN.Certificate.SharedKeys.v19860, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove167), (EN.Certificate.SharedKeys.v21073, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove168), (EN.Certificate.SharedKeys.v23132, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove169), (EN.Certificate.SharedKeys.v27243, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove236), (EN.Certificate.SharedKeys.v27256, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove171), (EN.Certificate.SharedKeys.v31252, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (EN.Certificate.SharedKeys.v23136, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove173), (EN.Certificate.SharedKeys.v27244, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove237), (EN.Certificate.SharedKeys.v27257, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove175), (EN.Certificate.SharedKeys.v31253, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove176), (EN.Certificate.SharedKeys.v30724, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove177), (EN.Certificate.SharedKeys.v36987, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove178), (EN.Certificate.SharedKeys.v36996, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove179), (EN.Certificate.SharedKeys.v38111, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v34839, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove181), (EN.Certificate.SharedKeys.v35401, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove182), (EN.Certificate.SharedKeys.v35411, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove183), (EN.Certificate.SharedKeys.v36101, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (EN.Certificate.SharedKeys.v38679, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove185), (EN.Certificate.SharedKeys.v39719, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v39733, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (EN.Certificate.SharedKeys.v40286, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v38680, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove189), (EN.Certificate.SharedKeys.v39720, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (EN.Certificate.SharedKeys.v39734, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove191), (EN.Certificate.SharedKeys.v40287, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40519, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove193), (EN.Certificate.SharedKeys.v40777, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40787, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40879, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11456
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11472

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09388 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (458259) 67108864, #[(⟨6, 1791, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09393, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v19357, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove240), (EN.Certificate.SharedKeys.v19850, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove166), (EN.Certificate.SharedKeys.v21000, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove198), (EN.Certificate.SharedKeys.v21073, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove168), (EN.Certificate.SharedKeys.v26910, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove199), (EN.Certificate.SharedKeys.v27243, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove236), (EN.Certificate.SharedKeys.v31101, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove200), (EN.Certificate.SharedKeys.v31252, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (EN.Certificate.SharedKeys.v26912, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove201), (EN.Certificate.SharedKeys.v27244, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove237), (EN.Certificate.SharedKeys.v31103, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove202), (EN.Certificate.SharedKeys.v31253, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove176), (EN.Certificate.SharedKeys.v36913, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove203), (EN.Certificate.SharedKeys.v36987, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove178), (EN.Certificate.SharedKeys.v38071, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove204), (EN.Certificate.SharedKeys.v38111, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v35222, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove241), (EN.Certificate.SharedKeys.v35401, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove182), (EN.Certificate.SharedKeys.v35966, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove206), (EN.Certificate.SharedKeys.v36101, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (EN.Certificate.SharedKeys.v39614, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove207), (EN.Certificate.SharedKeys.v39719, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v40210, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (EN.Certificate.SharedKeys.v40286, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v39615, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove209), (EN.Certificate.SharedKeys.v39720, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (EN.Certificate.SharedKeys.v40211, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove210), (EN.Certificate.SharedKeys.v40287, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40701, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove211), (EN.Certificate.SharedKeys.v40777, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40843, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40879, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09388 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-28519) 33554432, #[(⟨6, 1791, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7151, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09392, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v19366, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove213), (EN.Certificate.SharedKeys.v19860, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove167), (EN.Certificate.SharedKeys.v21000, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove198), (EN.Certificate.SharedKeys.v21073, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove168), (EN.Certificate.SharedKeys.v26935, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove214), (EN.Certificate.SharedKeys.v27256, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove171), (EN.Certificate.SharedKeys.v31101, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove200), (EN.Certificate.SharedKeys.v31252, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (EN.Certificate.SharedKeys.v26937, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove215), (EN.Certificate.SharedKeys.v27257, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove175), (EN.Certificate.SharedKeys.v31103, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove202), (EN.Certificate.SharedKeys.v31253, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove176), (EN.Certificate.SharedKeys.v36935, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove216), (EN.Certificate.SharedKeys.v36996, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove179), (EN.Certificate.SharedKeys.v38071, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove204), (EN.Certificate.SharedKeys.v38111, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v35231, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove217), (EN.Certificate.SharedKeys.v35411, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove183), (EN.Certificate.SharedKeys.v35966, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove206), (EN.Certificate.SharedKeys.v36101, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (EN.Certificate.SharedKeys.v39628, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove218), (EN.Certificate.SharedKeys.v39733, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (EN.Certificate.SharedKeys.v40210, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (EN.Certificate.SharedKeys.v40286, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v39629, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove219), (EN.Certificate.SharedKeys.v39734, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove191), (EN.Certificate.SharedKeys.v40211, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove210), (EN.Certificate.SharedKeys.v40287, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40711, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove220), (EN.Certificate.SharedKeys.v40787, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40843, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40879, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09388 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-201871) 67108864, #[(⟨6, 1791, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09391, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v22624, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove222), (EN.Certificate.SharedKeys.v23132, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove169), (EN.Certificate.SharedKeys.v26910, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove199), (EN.Certificate.SharedKeys.v27243, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove236), (EN.Certificate.SharedKeys.v26935, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove214), (EN.Certificate.SharedKeys.v27256, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove171), (EN.Certificate.SharedKeys.v31101, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove200), (EN.Certificate.SharedKeys.v31252, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (EN.Certificate.SharedKeys.v30378, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove223), (EN.Certificate.SharedKeys.v30724, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove177), (EN.Certificate.SharedKeys.v36913, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove203), (EN.Certificate.SharedKeys.v36987, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove178), (EN.Certificate.SharedKeys.v36935, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove216), (EN.Certificate.SharedKeys.v36996, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove179), (EN.Certificate.SharedKeys.v38071, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove204), (EN.Certificate.SharedKeys.v38111, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v38618, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove224), (EN.Certificate.SharedKeys.v38679, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove185), (EN.Certificate.SharedKeys.v39614, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove207), (EN.Certificate.SharedKeys.v39719, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v39628, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove218), (EN.Certificate.SharedKeys.v39733, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (EN.Certificate.SharedKeys.v40210, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (EN.Certificate.SharedKeys.v40286, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v40473, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove225), (EN.Certificate.SharedKeys.v40519, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove193), (EN.Certificate.SharedKeys.v40701, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove211), (EN.Certificate.SharedKeys.v40777, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40711, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove220), (EN.Certificate.SharedKeys.v40787, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40843, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40879, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09388 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (236433) 33554432, #[(⟨6, 1791, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39663, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09390, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v22628, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove239), (EN.Certificate.SharedKeys.v23136, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove173), (EN.Certificate.SharedKeys.v26912, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove201), (EN.Certificate.SharedKeys.v27244, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove237), (EN.Certificate.SharedKeys.v26937, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove215), (EN.Certificate.SharedKeys.v27257, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove175), (EN.Certificate.SharedKeys.v31103, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove202), (EN.Certificate.SharedKeys.v31253, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove176), (EN.Certificate.SharedKeys.v30378, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove223), (EN.Certificate.SharedKeys.v30724, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove177), (EN.Certificate.SharedKeys.v36913, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove203), (EN.Certificate.SharedKeys.v36987, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove178), (EN.Certificate.SharedKeys.v36935, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove216), (EN.Certificate.SharedKeys.v36996, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove179), (EN.Certificate.SharedKeys.v38071, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove204), (EN.Certificate.SharedKeys.v38111, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v38619, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove227), (EN.Certificate.SharedKeys.v38680, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove189), (EN.Certificate.SharedKeys.v39615, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove209), (EN.Certificate.SharedKeys.v39720, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (EN.Certificate.SharedKeys.v39629, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove219), (EN.Certificate.SharedKeys.v39734, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove191), (EN.Certificate.SharedKeys.v40211, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove210), (EN.Certificate.SharedKeys.v40287, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40473, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove225), (EN.Certificate.SharedKeys.v40519, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove193), (EN.Certificate.SharedKeys.v40701, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove211), (EN.Certificate.SharedKeys.v40777, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40711, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove220), (EN.Certificate.SharedKeys.v40787, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40843, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40879, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09388 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (719) 67108864, #[(⟨6, 1791, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58999, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09389, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v34755, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove226), (EN.Certificate.SharedKeys.v34839, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove181), (EN.Certificate.SharedKeys.v35222, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove241), (EN.Certificate.SharedKeys.v35401, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove182), (EN.Certificate.SharedKeys.v35231, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove217), (EN.Certificate.SharedKeys.v35411, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove183), (EN.Certificate.SharedKeys.v35966, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove206), (EN.Certificate.SharedKeys.v36101, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (EN.Certificate.SharedKeys.v38618, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove224), (EN.Certificate.SharedKeys.v38679, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove185), (EN.Certificate.SharedKeys.v39614, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove207), (EN.Certificate.SharedKeys.v39719, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v39628, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove218), (EN.Certificate.SharedKeys.v39733, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (EN.Certificate.SharedKeys.v40210, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (EN.Certificate.SharedKeys.v40286, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v38619, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove227), (EN.Certificate.SharedKeys.v38680, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove189), (EN.Certificate.SharedKeys.v39615, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove209), (EN.Certificate.SharedKeys.v39720, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (EN.Certificate.SharedKeys.v39629, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove219), (EN.Certificate.SharedKeys.v39734, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove191), (EN.Certificate.SharedKeys.v40211, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove210), (EN.Certificate.SharedKeys.v40287, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40473, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove225), (EN.Certificate.SharedKeys.v40519, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove193), (EN.Certificate.SharedKeys.v40701, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove211), (EN.Certificate.SharedKeys.v40777, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40711, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove220), (EN.Certificate.SharedKeys.v40787, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40843, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40879, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03696 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3362275) 67108864, #[(⟨5, 511, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03700, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove133), (EN.Certificate.SharedKeys.v09401, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove134), (EN.Certificate.SharedKeys.v11635, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove135), (EN.Certificate.SharedKeys.v11666, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove136), (EN.Certificate.SharedKeys.v11922, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove137), (EN.Certificate.SharedKeys.v14142, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove138), (EN.Certificate.SharedKeys.v15281, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove139), (EN.Certificate.SharedKeys.v15323, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove243), (EN.Certificate.SharedKeys.v15727, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove141), (EN.Certificate.SharedKeys.v14170, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove142), (EN.Certificate.SharedKeys.v15287, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove143), (EN.Certificate.SharedKeys.v15337, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove144), (EN.Certificate.SharedKeys.v15732, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove145), (EN.Certificate.SharedKeys.v15595, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove146), (EN.Certificate.SharedKeys.v15831, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove147), (EN.Certificate.SharedKeys.v15860, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove244), (EN.Certificate.SharedKeys.v15910, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03696 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-4116219) 67108864, #[(⟨5, 511, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15871, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03701, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove133), (EN.Certificate.SharedKeys.v09400, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v11635, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove135), (EN.Certificate.SharedKeys.v11664, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove151), (EN.Certificate.SharedKeys.v11922, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove137), (EN.Certificate.SharedKeys.v14140, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove152), (EN.Certificate.SharedKeys.v15281, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove139), (EN.Certificate.SharedKeys.v15322, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove245), (EN.Certificate.SharedKeys.v15727, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove141), (EN.Certificate.SharedKeys.v14168, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove154), (EN.Certificate.SharedKeys.v15287, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove143), (EN.Certificate.SharedKeys.v15335, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove155), (EN.Certificate.SharedKeys.v15732, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove145), (EN.Certificate.SharedKeys.v15592, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove156), (EN.Certificate.SharedKeys.v15831, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove147), (EN.Certificate.SharedKeys.v15859, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove246), (EN.Certificate.SharedKeys.v15910, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03696 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-171689) 16777216, #[(⟨5, 511, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 1791, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03699, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove133), (EN.Certificate.SharedKeys.v09423, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove158), (EN.Certificate.SharedKeys.v11664, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove151), (EN.Certificate.SharedKeys.v11666, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove136), (EN.Certificate.SharedKeys.v11922, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove137), (EN.Certificate.SharedKeys.v14092, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove159), (EN.Certificate.SharedKeys.v15322, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove245), (EN.Certificate.SharedKeys.v15323, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove243), (EN.Certificate.SharedKeys.v15727, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove141), (EN.Certificate.SharedKeys.v14199, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove160), (EN.Certificate.SharedKeys.v15335, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove155), (EN.Certificate.SharedKeys.v15337, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove144), (EN.Certificate.SharedKeys.v15732, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove145), (EN.Certificate.SharedKeys.v15561, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove161), (EN.Certificate.SharedKeys.v15859, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove246), (EN.Certificate.SharedKeys.v15860, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove244), (EN.Certificate.SharedKeys.v15910, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03696 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-765079) 67108864, #[(⟨5, 511, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15871, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03698, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove133), (EN.Certificate.SharedKeys.v12171, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove247), (EN.Certificate.SharedKeys.v14140, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove152), (EN.Certificate.SharedKeys.v14142, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove138), (EN.Certificate.SharedKeys.v15281, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove139), (EN.Certificate.SharedKeys.v14092, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove159), (EN.Certificate.SharedKeys.v15322, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove245), (EN.Certificate.SharedKeys.v15323, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove243), (EN.Certificate.SharedKeys.v15727, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove141), (EN.Certificate.SharedKeys.v14370, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove248), (EN.Certificate.SharedKeys.v15592, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove156), (EN.Certificate.SharedKeys.v15595, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove146), (EN.Certificate.SharedKeys.v15831, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove147), (EN.Certificate.SharedKeys.v15561, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove161), (EN.Certificate.SharedKeys.v15859, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove246), (EN.Certificate.SharedKeys.v15860, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove244), (EN.Certificate.SharedKeys.v15910, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03696 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-29309) 2097152, #[(⟨5, 511, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 511, 0, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 5879, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15871, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03697, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove133), (EN.Certificate.SharedKeys.v12221, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove235), (EN.Certificate.SharedKeys.v14168, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove154), (EN.Certificate.SharedKeys.v14170, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove142), (EN.Certificate.SharedKeys.v15287, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove143), (EN.Certificate.SharedKeys.v14199, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove160), (EN.Certificate.SharedKeys.v15335, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove155), (EN.Certificate.SharedKeys.v15337, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove144), (EN.Certificate.SharedKeys.v15732, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove145), (EN.Certificate.SharedKeys.v14370, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove248), (EN.Certificate.SharedKeys.v15592, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove156), (EN.Certificate.SharedKeys.v15595, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove146), (EN.Certificate.SharedKeys.v15831, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove147), (EN.Certificate.SharedKeys.v15561, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove161), (EN.Certificate.SharedKeys.v15859, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove246), (EN.Certificate.SharedKeys.v15860, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove244), (EN.Certificate.SharedKeys.v15910, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09395 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-26743) 4194304, #[(⟨6, 1791, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09401, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v17901, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove165), (EN.Certificate.SharedKeys.v19852, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove166), (EN.Certificate.SharedKeys.v19858, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove167), (EN.Certificate.SharedKeys.v21074, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove168), (EN.Certificate.SharedKeys.v23133, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove169), (EN.Certificate.SharedKeys.v27245, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove170), (EN.Certificate.SharedKeys.v27253, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove171), (EN.Certificate.SharedKeys.v31254, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (EN.Certificate.SharedKeys.v23137, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove173), (EN.Certificate.SharedKeys.v27246, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove174), (EN.Certificate.SharedKeys.v27255, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove175), (EN.Certificate.SharedKeys.v31255, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove176), (EN.Certificate.SharedKeys.v30725, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove177), (EN.Certificate.SharedKeys.v36988, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove178), (EN.Certificate.SharedKeys.v36995, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove179), (EN.Certificate.SharedKeys.v38113, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v34840, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove181), (EN.Certificate.SharedKeys.v35402, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove182), (EN.Certificate.SharedKeys.v35410, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove183), (EN.Certificate.SharedKeys.v36103, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (EN.Certificate.SharedKeys.v38681, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove185), (EN.Certificate.SharedKeys.v39721, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v39731, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (EN.Certificate.SharedKeys.v40288, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v38682, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove189), (EN.Certificate.SharedKeys.v39722, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (EN.Certificate.SharedKeys.v39732, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove191), (EN.Certificate.SharedKeys.v40289, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40520, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove193), (EN.Certificate.SharedKeys.v40778, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40786, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40880, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09395 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1103811) 67108864, #[(⟨6, 1791, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09400, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v19359, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove197), (EN.Certificate.SharedKeys.v19852, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove166), (EN.Certificate.SharedKeys.v21002, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove198), (EN.Certificate.SharedKeys.v21074, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove168), (EN.Certificate.SharedKeys.v26914, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove199), (EN.Certificate.SharedKeys.v27245, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove170), (EN.Certificate.SharedKeys.v31104, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove200), (EN.Certificate.SharedKeys.v31254, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (EN.Certificate.SharedKeys.v26916, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove201), (EN.Certificate.SharedKeys.v27246, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove174), (EN.Certificate.SharedKeys.v31106, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove202), (EN.Certificate.SharedKeys.v31255, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove176), (EN.Certificate.SharedKeys.v36916, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove203), (EN.Certificate.SharedKeys.v36988, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove178), (EN.Certificate.SharedKeys.v38073, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove204), (EN.Certificate.SharedKeys.v38113, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v35223, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove205), (EN.Certificate.SharedKeys.v35402, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove182), (EN.Certificate.SharedKeys.v35968, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove206), (EN.Certificate.SharedKeys.v36103, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (EN.Certificate.SharedKeys.v39616, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove207), (EN.Certificate.SharedKeys.v39721, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v40212, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (EN.Certificate.SharedKeys.v40288, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v39617, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove209), (EN.Certificate.SharedKeys.v39722, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (EN.Certificate.SharedKeys.v40213, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove210), (EN.Certificate.SharedKeys.v40289, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40702, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove211), (EN.Certificate.SharedKeys.v40778, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40844, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40880, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09395 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-596473) 67108864, #[(⟨6, 1791, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7151, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09399, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v19364, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove213), (EN.Certificate.SharedKeys.v19858, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove167), (EN.Certificate.SharedKeys.v21002, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove198), (EN.Certificate.SharedKeys.v21074, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove168), (EN.Certificate.SharedKeys.v26931, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove214), (EN.Certificate.SharedKeys.v27253, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove171), (EN.Certificate.SharedKeys.v31104, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove200), (EN.Certificate.SharedKeys.v31254, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (EN.Certificate.SharedKeys.v26933, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove215), (EN.Certificate.SharedKeys.v27255, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove175), (EN.Certificate.SharedKeys.v31106, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove202), (EN.Certificate.SharedKeys.v31255, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove176), (EN.Certificate.SharedKeys.v36932, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove216), (EN.Certificate.SharedKeys.v36995, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove179), (EN.Certificate.SharedKeys.v38073, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove204), (EN.Certificate.SharedKeys.v38113, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v35230, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove217), (EN.Certificate.SharedKeys.v35410, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove183), (EN.Certificate.SharedKeys.v35968, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove206), (EN.Certificate.SharedKeys.v36103, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (EN.Certificate.SharedKeys.v39626, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove218), (EN.Certificate.SharedKeys.v39731, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (EN.Certificate.SharedKeys.v40212, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (EN.Certificate.SharedKeys.v40288, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v39627, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove219), (EN.Certificate.SharedKeys.v39732, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove191), (EN.Certificate.SharedKeys.v40213, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove210), (EN.Certificate.SharedKeys.v40289, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40710, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove220), (EN.Certificate.SharedKeys.v40786, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40844, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40880, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09395 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-301715) 33554432, #[(⟨6, 1791, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09398, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v22625, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove222), (EN.Certificate.SharedKeys.v23133, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove169), (EN.Certificate.SharedKeys.v26914, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove199), (EN.Certificate.SharedKeys.v27245, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove170), (EN.Certificate.SharedKeys.v26931, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove214), (EN.Certificate.SharedKeys.v27253, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove171), (EN.Certificate.SharedKeys.v31104, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove200), (EN.Certificate.SharedKeys.v31254, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (EN.Certificate.SharedKeys.v30379, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove223), (EN.Certificate.SharedKeys.v30725, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove177), (EN.Certificate.SharedKeys.v36916, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove203), (EN.Certificate.SharedKeys.v36988, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove178), (EN.Certificate.SharedKeys.v36932, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove216), (EN.Certificate.SharedKeys.v36995, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove179), (EN.Certificate.SharedKeys.v38073, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove204), (EN.Certificate.SharedKeys.v38113, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v38620, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove224), (EN.Certificate.SharedKeys.v38681, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove185), (EN.Certificate.SharedKeys.v39616, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove207), (EN.Certificate.SharedKeys.v39721, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v39626, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove218), (EN.Certificate.SharedKeys.v39731, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (EN.Certificate.SharedKeys.v40212, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (EN.Certificate.SharedKeys.v40288, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v40474, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove225), (EN.Certificate.SharedKeys.v40520, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove193), (EN.Certificate.SharedKeys.v40702, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove211), (EN.Certificate.SharedKeys.v40778, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40710, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove220), (EN.Certificate.SharedKeys.v40786, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40844, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40880, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09395 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-331421) 33554432, #[(⟨6, 1791, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39663, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09397, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v22629, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove239), (EN.Certificate.SharedKeys.v23137, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove173), (EN.Certificate.SharedKeys.v26916, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove201), (EN.Certificate.SharedKeys.v27246, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove174), (EN.Certificate.SharedKeys.v26933, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove215), (EN.Certificate.SharedKeys.v27255, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove175), (EN.Certificate.SharedKeys.v31106, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove202), (EN.Certificate.SharedKeys.v31255, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove176), (EN.Certificate.SharedKeys.v30379, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove223), (EN.Certificate.SharedKeys.v30725, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove177), (EN.Certificate.SharedKeys.v36916, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove203), (EN.Certificate.SharedKeys.v36988, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove178), (EN.Certificate.SharedKeys.v36932, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove216), (EN.Certificate.SharedKeys.v36995, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove179), (EN.Certificate.SharedKeys.v38073, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove204), (EN.Certificate.SharedKeys.v38113, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v38621, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove227), (EN.Certificate.SharedKeys.v38682, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove189), (EN.Certificate.SharedKeys.v39617, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove209), (EN.Certificate.SharedKeys.v39722, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (EN.Certificate.SharedKeys.v39627, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove219), (EN.Certificate.SharedKeys.v39732, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove191), (EN.Certificate.SharedKeys.v40213, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove210), (EN.Certificate.SharedKeys.v40289, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40474, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove225), (EN.Certificate.SharedKeys.v40520, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove193), (EN.Certificate.SharedKeys.v40702, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove211), (EN.Certificate.SharedKeys.v40778, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40710, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove220), (EN.Certificate.SharedKeys.v40786, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40844, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40880, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09395 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (2595) 8388608, #[(⟨6, 1791, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58999, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09396, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v34756, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove226), (EN.Certificate.SharedKeys.v34840, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove181), (EN.Certificate.SharedKeys.v35223, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove205), (EN.Certificate.SharedKeys.v35402, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove182), (EN.Certificate.SharedKeys.v35230, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove217), (EN.Certificate.SharedKeys.v35410, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove183), (EN.Certificate.SharedKeys.v35968, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove206), (EN.Certificate.SharedKeys.v36103, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (EN.Certificate.SharedKeys.v38620, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove224), (EN.Certificate.SharedKeys.v38681, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove185), (EN.Certificate.SharedKeys.v39616, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove207), (EN.Certificate.SharedKeys.v39721, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v39626, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove218), (EN.Certificate.SharedKeys.v39731, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (EN.Certificate.SharedKeys.v40212, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (EN.Certificate.SharedKeys.v40288, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v38621, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove227), (EN.Certificate.SharedKeys.v38682, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove189), (EN.Certificate.SharedKeys.v39617, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove209), (EN.Certificate.SharedKeys.v39722, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (EN.Certificate.SharedKeys.v39627, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove219), (EN.Certificate.SharedKeys.v39732, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove191), (EN.Certificate.SharedKeys.v40213, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove210), (EN.Certificate.SharedKeys.v40289, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40474, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove225), (EN.Certificate.SharedKeys.v40520, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove193), (EN.Certificate.SharedKeys.v40702, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove211), (EN.Certificate.SharedKeys.v40778, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40710, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove220), (EN.Certificate.SharedKeys.v40786, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40844, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40880, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11472
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11488

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03713 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1506875) 67108864, #[(⟨5, 511, 2, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4095, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03717, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove133), (EN.Certificate.SharedKeys.v09407, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v11686, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove135), (EN.Certificate.SharedKeys.v11686, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove151), (EN.Certificate.SharedKeys.v11927, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove137), (EN.Certificate.SharedKeys.v14056, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove152), (EN.Certificate.SharedKeys.v15294, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove232), (EN.Certificate.SharedKeys.v15294, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove242), (EN.Certificate.SharedKeys.v15743, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove141), (EN.Certificate.SharedKeys.v14176, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove154), (EN.Certificate.SharedKeys.v15365, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove233), (EN.Certificate.SharedKeys.v15365, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove249), (EN.Certificate.SharedKeys.v15783, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove145), (EN.Certificate.SharedKeys.v15514, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove156), (EN.Certificate.SharedKeys.v15837, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove147), (EN.Certificate.SharedKeys.v15837, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove234), (EN.Certificate.SharedKeys.v15915, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03713 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-78255) 8388608, #[(⟨5, 511, 2, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15871, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03716, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove229), (EN.Certificate.SharedKeys.v09473, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove134), (EN.Certificate.SharedKeys.v11686, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove135), (EN.Certificate.SharedKeys.v11754, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove136), (EN.Certificate.SharedKeys.v11927, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove137), (EN.Certificate.SharedKeys.v14245, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove138), (EN.Certificate.SharedKeys.v15294, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove232), (EN.Certificate.SharedKeys.v15404, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove250), (EN.Certificate.SharedKeys.v15743, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove141), (EN.Certificate.SharedKeys.v14318, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove142), (EN.Certificate.SharedKeys.v15365, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove233), (EN.Certificate.SharedKeys.v15416, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove144), (EN.Certificate.SharedKeys.v15783, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove145), (EN.Certificate.SharedKeys.v15635, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove146), (EN.Certificate.SharedKeys.v15837, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove147), (EN.Certificate.SharedKeys.v15877, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove251), (EN.Certificate.SharedKeys.v15915, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-78255) 8388608, #[(⟨5, 511, 2, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15871, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03713 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-209937) 16777216, #[(⟨5, 511, 2, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 15871, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03715, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove133), (EN.Certificate.SharedKeys.v12141, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove163), (EN.Certificate.SharedKeys.v14056, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove152), (EN.Certificate.SharedKeys.v14245, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove138), (EN.Certificate.SharedKeys.v15294, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove232), (EN.Certificate.SharedKeys.v14245, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove159), (EN.Certificate.SharedKeys.v15294, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove242), (EN.Certificate.SharedKeys.v15404, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove250), (EN.Certificate.SharedKeys.v15743, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove141), (EN.Certificate.SharedKeys.v14330, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove164), (EN.Certificate.SharedKeys.v15514, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove156), (EN.Certificate.SharedKeys.v15635, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove146), (EN.Certificate.SharedKeys.v15837, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove147), (EN.Certificate.SharedKeys.v15635, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove161), (EN.Certificate.SharedKeys.v15837, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove234), (EN.Certificate.SharedKeys.v15877, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove251), (EN.Certificate.SharedKeys.v15915, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03713 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-824493) 67108864, #[(⟨5, 511, 2, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7167, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 15871, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03714, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove133), (EN.Certificate.SharedKeys.v12227, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove235), (EN.Certificate.SharedKeys.v14176, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove154), (EN.Certificate.SharedKeys.v14318, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove142), (EN.Certificate.SharedKeys.v15365, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove233), (EN.Certificate.SharedKeys.v14318, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove160), (EN.Certificate.SharedKeys.v15365, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove249), (EN.Certificate.SharedKeys.v15416, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove144), (EN.Certificate.SharedKeys.v15783, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove145), (EN.Certificate.SharedKeys.v14330, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove164), (EN.Certificate.SharedKeys.v15514, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove156), (EN.Certificate.SharedKeys.v15635, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove146), (EN.Certificate.SharedKeys.v15837, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove147), (EN.Certificate.SharedKeys.v15635, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove161), (EN.Certificate.SharedKeys.v15837, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove234), (EN.Certificate.SharedKeys.v15877, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove251), (EN.Certificate.SharedKeys.v15915, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09402 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1506681) 33554432, #[(⟨6, 1791, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15359, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61183, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114687, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09407, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v17902, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove165), (EN.Certificate.SharedKeys.v19861, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove166), (EN.Certificate.SharedKeys.v19861, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove167), (EN.Certificate.SharedKeys.v21075, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove168), (EN.Certificate.SharedKeys.v23118, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove169), (EN.Certificate.SharedKeys.v27247, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove236), (EN.Certificate.SharedKeys.v27247, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove252), (EN.Certificate.SharedKeys.v31257, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (EN.Certificate.SharedKeys.v23138, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove173), (EN.Certificate.SharedKeys.v27259, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove237), (EN.Certificate.SharedKeys.v27259, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove253), (EN.Certificate.SharedKeys.v31266, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove176), (EN.Certificate.SharedKeys.v30710, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove177), (EN.Certificate.SharedKeys.v36989, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove178), (EN.Certificate.SharedKeys.v36989, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove238), (EN.Certificate.SharedKeys.v38114, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v34848, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove181), (EN.Certificate.SharedKeys.v35428, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove182), (EN.Certificate.SharedKeys.v35428, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove183), (EN.Certificate.SharedKeys.v36118, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (EN.Certificate.SharedKeys.v38683, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove185), (EN.Certificate.SharedKeys.v39735, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v39735, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (EN.Certificate.SharedKeys.v40290, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v38691, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove189), (EN.Certificate.SharedKeys.v39746, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (EN.Certificate.SharedKeys.v39746, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove191), (EN.Certificate.SharedKeys.v40299, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40521, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove193), (EN.Certificate.SharedKeys.v40788, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40788, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40881, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09402 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-356029) 33554432, #[(⟨6, 1791, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09406, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove231), (EN.Certificate.SharedKeys.v19367, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove197), (EN.Certificate.SharedKeys.v19861, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove166), (EN.Certificate.SharedKeys.v21004, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove198), (EN.Certificate.SharedKeys.v21075, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove168), (EN.Certificate.SharedKeys.v26917, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove199), (EN.Certificate.SharedKeys.v27247, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove236), (EN.Certificate.SharedKeys.v31108, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove200), (EN.Certificate.SharedKeys.v31257, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (EN.Certificate.SharedKeys.v26938, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove201), (EN.Certificate.SharedKeys.v27259, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove237), (EN.Certificate.SharedKeys.v31116, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove202), (EN.Certificate.SharedKeys.v31266, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove176), (EN.Certificate.SharedKeys.v36918, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove203), (EN.Certificate.SharedKeys.v36989, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove178), (EN.Certificate.SharedKeys.v38075, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove204), (EN.Certificate.SharedKeys.v38114, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v35239, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove205), (EN.Certificate.SharedKeys.v35428, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove182), (EN.Certificate.SharedKeys.v35976, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove206), (EN.Certificate.SharedKeys.v36118, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (EN.Certificate.SharedKeys.v39630, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove207), (EN.Certificate.SharedKeys.v39735, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v40214, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (EN.Certificate.SharedKeys.v40290, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v39641, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove209), (EN.Certificate.SharedKeys.v39746, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (EN.Certificate.SharedKeys.v40223, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove210), (EN.Certificate.SharedKeys.v40299, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40712, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove211), (EN.Certificate.SharedKeys.v40788, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40845, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40881, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-356029) 33554432, #[(⟨6, 1791, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09402 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-298803) 16777216, #[(⟨6, 1791, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111615, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114559, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09405, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v22612, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove222), (EN.Certificate.SharedKeys.v23118, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove169), (EN.Certificate.SharedKeys.v26917, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove199), (EN.Certificate.SharedKeys.v27247, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove236), (EN.Certificate.SharedKeys.v26917, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove214), (EN.Certificate.SharedKeys.v27247, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove252), (EN.Certificate.SharedKeys.v31108, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove200), (EN.Certificate.SharedKeys.v31257, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (EN.Certificate.SharedKeys.v30366, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove223), (EN.Certificate.SharedKeys.v30710, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove177), (EN.Certificate.SharedKeys.v36918, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove203), (EN.Certificate.SharedKeys.v36989, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove178), (EN.Certificate.SharedKeys.v36918, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove216), (EN.Certificate.SharedKeys.v36989, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove238), (EN.Certificate.SharedKeys.v38075, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove204), (EN.Certificate.SharedKeys.v38114, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v38622, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove224), (EN.Certificate.SharedKeys.v38683, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove185), (EN.Certificate.SharedKeys.v39630, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove207), (EN.Certificate.SharedKeys.v39735, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v39630, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove218), (EN.Certificate.SharedKeys.v39735, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (EN.Certificate.SharedKeys.v40214, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (EN.Certificate.SharedKeys.v40290, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v40475, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove225), (EN.Certificate.SharedKeys.v40521, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove193), (EN.Certificate.SharedKeys.v40712, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove211), (EN.Certificate.SharedKeys.v40788, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40712, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove220), (EN.Certificate.SharedKeys.v40788, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40845, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40881, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09402 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1826067) 67108864, #[(⟨6, 1791, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39663, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111615, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114559, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09404, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v22630, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove239), (EN.Certificate.SharedKeys.v23138, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove173), (EN.Certificate.SharedKeys.v26938, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove201), (EN.Certificate.SharedKeys.v27259, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove237), (EN.Certificate.SharedKeys.v26938, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove215), (EN.Certificate.SharedKeys.v27259, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove253), (EN.Certificate.SharedKeys.v31116, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove202), (EN.Certificate.SharedKeys.v31266, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove176), (EN.Certificate.SharedKeys.v30366, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove223), (EN.Certificate.SharedKeys.v30710, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove177), (EN.Certificate.SharedKeys.v36918, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove203), (EN.Certificate.SharedKeys.v36989, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove178), (EN.Certificate.SharedKeys.v36918, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove216), (EN.Certificate.SharedKeys.v36989, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove238), (EN.Certificate.SharedKeys.v38075, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove204), (EN.Certificate.SharedKeys.v38114, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v38630, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove227), (EN.Certificate.SharedKeys.v38691, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove189), (EN.Certificate.SharedKeys.v39641, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove209), (EN.Certificate.SharedKeys.v39746, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (EN.Certificate.SharedKeys.v39641, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove219), (EN.Certificate.SharedKeys.v39746, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove191), (EN.Certificate.SharedKeys.v40223, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove210), (EN.Certificate.SharedKeys.v40299, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40475, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove225), (EN.Certificate.SharedKeys.v40521, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove193), (EN.Certificate.SharedKeys.v40712, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove211), (EN.Certificate.SharedKeys.v40788, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40712, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove220), (EN.Certificate.SharedKeys.v40788, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40845, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40881, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09402 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1018207) 33554432, #[(⟨6, 1791, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58999, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59135, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61179, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114559, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09403, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v34763, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove226), (EN.Certificate.SharedKeys.v34848, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove181), (EN.Certificate.SharedKeys.v35239, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove205), (EN.Certificate.SharedKeys.v35428, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove182), (EN.Certificate.SharedKeys.v35239, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove217), (EN.Certificate.SharedKeys.v35428, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove183), (EN.Certificate.SharedKeys.v35976, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove206), (EN.Certificate.SharedKeys.v36118, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (EN.Certificate.SharedKeys.v38622, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove224), (EN.Certificate.SharedKeys.v38683, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove185), (EN.Certificate.SharedKeys.v39630, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove207), (EN.Certificate.SharedKeys.v39735, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v39630, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove218), (EN.Certificate.SharedKeys.v39735, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (EN.Certificate.SharedKeys.v40214, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (EN.Certificate.SharedKeys.v40290, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v38630, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove227), (EN.Certificate.SharedKeys.v38691, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove189), (EN.Certificate.SharedKeys.v39641, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove209), (EN.Certificate.SharedKeys.v39746, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (EN.Certificate.SharedKeys.v39641, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove219), (EN.Certificate.SharedKeys.v39746, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove191), (EN.Certificate.SharedKeys.v40223, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove210), (EN.Certificate.SharedKeys.v40299, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40475, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove225), (EN.Certificate.SharedKeys.v40521, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove193), (EN.Certificate.SharedKeys.v40712, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove211), (EN.Certificate.SharedKeys.v40788, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40712, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove220), (EN.Certificate.SharedKeys.v40788, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40845, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40881, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03726 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-149035) 8388608, #[(⟨5, 511, 2, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4095, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 8191, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03729, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove133), (EN.Certificate.SharedKeys.v09412, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v11692, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove135), (EN.Certificate.SharedKeys.v11692, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove151), (EN.Certificate.SharedKeys.v11932, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove137), (EN.Certificate.SharedKeys.v14069, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove152), (EN.Certificate.SharedKeys.v15306, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove232), (EN.Certificate.SharedKeys.v15306, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove242), (EN.Certificate.SharedKeys.v15754, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove141), (EN.Certificate.SharedKeys.v14069, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove154), (EN.Certificate.SharedKeys.v15306, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove233), (EN.Certificate.SharedKeys.v15306, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove249), (EN.Certificate.SharedKeys.v15754, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove145), (EN.Certificate.SharedKeys.v15519, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove156), (EN.Certificate.SharedKeys.v15842, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove147), (EN.Certificate.SharedKeys.v15842, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove234), (EN.Certificate.SharedKeys.v15919, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03726 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-389907) 33554432, #[(⟨5, 511, 2, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 9, 11, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15871, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 10, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03728, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove229), (EN.Certificate.SharedKeys.v09479, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove134), (EN.Certificate.SharedKeys.v11692, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove135), (EN.Certificate.SharedKeys.v11759, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove136), (EN.Certificate.SharedKeys.v11932, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove137), (EN.Certificate.SharedKeys.v14272, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove138), (EN.Certificate.SharedKeys.v15306, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove232), (EN.Certificate.SharedKeys.v15410, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove140), (EN.Certificate.SharedKeys.v15754, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove141), (EN.Certificate.SharedKeys.v14272, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove142), (EN.Certificate.SharedKeys.v15306, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove233), (EN.Certificate.SharedKeys.v15410, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove144), (EN.Certificate.SharedKeys.v15754, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove145), (EN.Certificate.SharedKeys.v15655, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove146), (EN.Certificate.SharedKeys.v15842, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove147), (EN.Certificate.SharedKeys.v15882, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove148), (EN.Certificate.SharedKeys.v15919, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-389907) 33554432, #[(⟨5, 511, 2, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 9, 11, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15871, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 10, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03726 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-282205) 33554432, #[(⟨5, 511, 2, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 9, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 15871, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 10, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03727, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove162), (EN.Certificate.SharedKeys.v12166, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove163), (EN.Certificate.SharedKeys.v14069, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove152), (EN.Certificate.SharedKeys.v14272, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove138), (EN.Certificate.SharedKeys.v15306, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove232), (EN.Certificate.SharedKeys.v14272, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove159), (EN.Certificate.SharedKeys.v15306, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove242), (EN.Certificate.SharedKeys.v15410, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove140), (EN.Certificate.SharedKeys.v15754, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove141), (EN.Certificate.SharedKeys.v14348, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove164), (EN.Certificate.SharedKeys.v15519, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove156), (EN.Certificate.SharedKeys.v15655, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove146), (EN.Certificate.SharedKeys.v15842, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove147), (EN.Certificate.SharedKeys.v15655, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove161), (EN.Certificate.SharedKeys.v15842, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove234), (EN.Certificate.SharedKeys.v15882, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove148), (EN.Certificate.SharedKeys.v15919, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-282205) 33554432, #[(⟨5, 511, 2, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 9, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 15871, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 10, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows11488
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11504

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09408 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (61189) 16777216, #[(⟨6, 1791, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15359, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48127, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61183, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 114175, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114495, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114687, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09412, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v17903, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove165), (EN.Certificate.SharedKeys.v19862, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove166), (EN.Certificate.SharedKeys.v19862, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove167), (EN.Certificate.SharedKeys.v21076, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove168), (EN.Certificate.SharedKeys.v23120, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove169), (EN.Certificate.SharedKeys.v27249, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove236), (EN.Certificate.SharedKeys.v27249, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove252), (EN.Certificate.SharedKeys.v31259, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (EN.Certificate.SharedKeys.v23120, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove173), (EN.Certificate.SharedKeys.v27249, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove237), (EN.Certificate.SharedKeys.v27249, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove253), (EN.Certificate.SharedKeys.v31259, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove176), (EN.Certificate.SharedKeys.v30711, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove177), (EN.Certificate.SharedKeys.v36990, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove178), (EN.Certificate.SharedKeys.v36990, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove238), (EN.Certificate.SharedKeys.v38115, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v34849, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove181), (EN.Certificate.SharedKeys.v35429, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove182), (EN.Certificate.SharedKeys.v35429, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove183), (EN.Certificate.SharedKeys.v36119, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (EN.Certificate.SharedKeys.v38684, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove185), (EN.Certificate.SharedKeys.v39736, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v39736, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (EN.Certificate.SharedKeys.v40291, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v38684, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove189), (EN.Certificate.SharedKeys.v39736, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (EN.Certificate.SharedKeys.v39736, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove191), (EN.Certificate.SharedKeys.v40291, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40522, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove193), (EN.Certificate.SharedKeys.v40789, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40789, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40882, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09408 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-806831) 67108864, #[(⟨6, 1791, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114558, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09411, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove231), (EN.Certificate.SharedKeys.v19368, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove197), (EN.Certificate.SharedKeys.v19862, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove166), (EN.Certificate.SharedKeys.v21005, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove198), (EN.Certificate.SharedKeys.v21076, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove168), (EN.Certificate.SharedKeys.v26919, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove199), (EN.Certificate.SharedKeys.v27249, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove236), (EN.Certificate.SharedKeys.v31109, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove200), (EN.Certificate.SharedKeys.v31259, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (EN.Certificate.SharedKeys.v26919, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove201), (EN.Certificate.SharedKeys.v27249, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove237), (EN.Certificate.SharedKeys.v31109, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove202), (EN.Certificate.SharedKeys.v31259, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove176), (EN.Certificate.SharedKeys.v36919, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove203), (EN.Certificate.SharedKeys.v36990, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove178), (EN.Certificate.SharedKeys.v38076, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove204), (EN.Certificate.SharedKeys.v38115, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v35240, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove205), (EN.Certificate.SharedKeys.v35429, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove182), (EN.Certificate.SharedKeys.v35977, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove206), (EN.Certificate.SharedKeys.v36119, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (EN.Certificate.SharedKeys.v39631, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove207), (EN.Certificate.SharedKeys.v39736, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v40215, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (EN.Certificate.SharedKeys.v40291, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v39631, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove209), (EN.Certificate.SharedKeys.v39736, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (EN.Certificate.SharedKeys.v40215, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove210), (EN.Certificate.SharedKeys.v40291, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40713, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove211), (EN.Certificate.SharedKeys.v40789, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40846, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40882, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-806831) 67108864, #[(⟨6, 1791, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114558, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09408 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1195229) 67108864, #[(⟨6, 1791, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39663, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111615, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114559, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09410, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove221), (EN.Certificate.SharedKeys.v22614, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove222), (EN.Certificate.SharedKeys.v23120, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove169), (EN.Certificate.SharedKeys.v26919, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove199), (EN.Certificate.SharedKeys.v27249, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove236), (EN.Certificate.SharedKeys.v26919, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove214), (EN.Certificate.SharedKeys.v27249, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove252), (EN.Certificate.SharedKeys.v31109, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove200), (EN.Certificate.SharedKeys.v31259, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (EN.Certificate.SharedKeys.v30367, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove223), (EN.Certificate.SharedKeys.v30711, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove177), (EN.Certificate.SharedKeys.v36919, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove203), (EN.Certificate.SharedKeys.v36990, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove178), (EN.Certificate.SharedKeys.v36919, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove216), (EN.Certificate.SharedKeys.v36990, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove238), (EN.Certificate.SharedKeys.v38076, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove204), (EN.Certificate.SharedKeys.v38115, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v38623, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove224), (EN.Certificate.SharedKeys.v38684, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove185), (EN.Certificate.SharedKeys.v39631, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove207), (EN.Certificate.SharedKeys.v39736, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v39631, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove218), (EN.Certificate.SharedKeys.v39736, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (EN.Certificate.SharedKeys.v40215, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (EN.Certificate.SharedKeys.v40291, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v40476, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove225), (EN.Certificate.SharedKeys.v40522, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove193), (EN.Certificate.SharedKeys.v40713, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove211), (EN.Certificate.SharedKeys.v40789, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40713, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove220), (EN.Certificate.SharedKeys.v40789, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40846, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40882, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1195229) 67108864, #[(⟨6, 1791, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39663, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111615, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114559, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09408 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-692991) 33554432, #[(⟨6, 1791, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58999, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59135, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61179, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113983, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114046, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 114047, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 114174, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114559, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09409, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v34764, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove226), (EN.Certificate.SharedKeys.v34849, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove181), (EN.Certificate.SharedKeys.v35240, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove205), (EN.Certificate.SharedKeys.v35429, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove182), (EN.Certificate.SharedKeys.v35240, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove217), (EN.Certificate.SharedKeys.v35429, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove183), (EN.Certificate.SharedKeys.v35977, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove206), (EN.Certificate.SharedKeys.v36119, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (EN.Certificate.SharedKeys.v38623, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove224), (EN.Certificate.SharedKeys.v38684, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove185), (EN.Certificate.SharedKeys.v39631, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove207), (EN.Certificate.SharedKeys.v39736, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v39631, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove218), (EN.Certificate.SharedKeys.v39736, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (EN.Certificate.SharedKeys.v40215, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (EN.Certificate.SharedKeys.v40291, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v38623, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove227), (EN.Certificate.SharedKeys.v38684, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove189), (EN.Certificate.SharedKeys.v39631, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove209), (EN.Certificate.SharedKeys.v39736, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (EN.Certificate.SharedKeys.v39631, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove219), (EN.Certificate.SharedKeys.v39736, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove191), (EN.Certificate.SharedKeys.v40215, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove210), (EN.Certificate.SharedKeys.v40291, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40476, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove225), (EN.Certificate.SharedKeys.v40522, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove193), (EN.Certificate.SharedKeys.v40713, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove211), (EN.Certificate.SharedKeys.v40789, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40713, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove220), (EN.Certificate.SharedKeys.v40789, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40846, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40882, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09413 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (409761) 67108864, #[(⟨6, 1791, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15359, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61183, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114687, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09418, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v17904, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove165), (EN.Certificate.SharedKeys.v19864, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove166), (EN.Certificate.SharedKeys.v19864, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove167), (EN.Certificate.SharedKeys.v21077, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove168), (EN.Certificate.SharedKeys.v23122, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove169), (EN.Certificate.SharedKeys.v27251, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove236), (EN.Certificate.SharedKeys.v27251, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove252), (EN.Certificate.SharedKeys.v31260, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (EN.Certificate.SharedKeys.v23140, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove173), (EN.Certificate.SharedKeys.v27261, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove237), (EN.Certificate.SharedKeys.v27261, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove253), (EN.Certificate.SharedKeys.v31267, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove176), (EN.Certificate.SharedKeys.v30714, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove177), (EN.Certificate.SharedKeys.v36992, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove178), (EN.Certificate.SharedKeys.v36992, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove238), (EN.Certificate.SharedKeys.v38116, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v34844, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove181), (EN.Certificate.SharedKeys.v35422, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove182), (EN.Certificate.SharedKeys.v35422, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove183), (EN.Certificate.SharedKeys.v36113, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (EN.Certificate.SharedKeys.v38685, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove185), (EN.Certificate.SharedKeys.v39737, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v39737, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (EN.Certificate.SharedKeys.v40292, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v38692, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove189), (EN.Certificate.SharedKeys.v39747, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (EN.Certificate.SharedKeys.v39747, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove191), (EN.Certificate.SharedKeys.v40300, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40523, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove193), (EN.Certificate.SharedKeys.v40790, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40790, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40883, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09413 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (382639) 67108864, #[(⟨6, 1791, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09417, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove231), (EN.Certificate.SharedKeys.v19369, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove197), (EN.Certificate.SharedKeys.v19864, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove166), (EN.Certificate.SharedKeys.v21006, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove198), (EN.Certificate.SharedKeys.v21077, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove168), (EN.Certificate.SharedKeys.v26920, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove199), (EN.Certificate.SharedKeys.v27251, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove236), (EN.Certificate.SharedKeys.v31110, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove200), (EN.Certificate.SharedKeys.v31260, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (EN.Certificate.SharedKeys.v26939, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove201), (EN.Certificate.SharedKeys.v27261, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove237), (EN.Certificate.SharedKeys.v31117, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove202), (EN.Certificate.SharedKeys.v31267, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove176), (EN.Certificate.SharedKeys.v36921, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove203), (EN.Certificate.SharedKeys.v36992, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove178), (EN.Certificate.SharedKeys.v38077, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove204), (EN.Certificate.SharedKeys.v38116, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v35234, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove205), (EN.Certificate.SharedKeys.v35422, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove182), (EN.Certificate.SharedKeys.v35971, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove206), (EN.Certificate.SharedKeys.v36113, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (EN.Certificate.SharedKeys.v39632, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove207), (EN.Certificate.SharedKeys.v39737, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v40216, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (EN.Certificate.SharedKeys.v40292, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v39642, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove209), (EN.Certificate.SharedKeys.v39747, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (EN.Certificate.SharedKeys.v40224, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove210), (EN.Certificate.SharedKeys.v40300, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40714, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove211), (EN.Certificate.SharedKeys.v40790, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40847, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40883, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (382639) 67108864, #[(⟨6, 1791, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09413 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1234155) 67108864, #[(⟨6, 1791, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111615, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114559, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09416, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v22615, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove222), (EN.Certificate.SharedKeys.v23122, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove169), (EN.Certificate.SharedKeys.v26920, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove199), (EN.Certificate.SharedKeys.v27251, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove236), (EN.Certificate.SharedKeys.v26920, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove214), (EN.Certificate.SharedKeys.v27251, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove252), (EN.Certificate.SharedKeys.v31110, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove200), (EN.Certificate.SharedKeys.v31260, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove172), (EN.Certificate.SharedKeys.v30369, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove223), (EN.Certificate.SharedKeys.v30714, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove177), (EN.Certificate.SharedKeys.v36921, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove203), (EN.Certificate.SharedKeys.v36992, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove178), (EN.Certificate.SharedKeys.v36921, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove216), (EN.Certificate.SharedKeys.v36992, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove238), (EN.Certificate.SharedKeys.v38077, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove204), (EN.Certificate.SharedKeys.v38116, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v38624, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove224), (EN.Certificate.SharedKeys.v38685, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove185), (EN.Certificate.SharedKeys.v39632, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove207), (EN.Certificate.SharedKeys.v39737, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v39632, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove218), (EN.Certificate.SharedKeys.v39737, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (EN.Certificate.SharedKeys.v40216, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (EN.Certificate.SharedKeys.v40292, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v40477, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove225), (EN.Certificate.SharedKeys.v40523, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove193), (EN.Certificate.SharedKeys.v40714, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove211), (EN.Certificate.SharedKeys.v40790, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40714, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove220), (EN.Certificate.SharedKeys.v40790, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40847, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40883, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09413 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-79337) 4194304, #[(⟨6, 1791, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39663, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111615, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114559, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09415, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v22631, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove239), (EN.Certificate.SharedKeys.v23140, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove173), (EN.Certificate.SharedKeys.v26939, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove201), (EN.Certificate.SharedKeys.v27261, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove237), (EN.Certificate.SharedKeys.v26939, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove215), (EN.Certificate.SharedKeys.v27261, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove253), (EN.Certificate.SharedKeys.v31117, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove202), (EN.Certificate.SharedKeys.v31267, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove176), (EN.Certificate.SharedKeys.v30369, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove223), (EN.Certificate.SharedKeys.v30714, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove177), (EN.Certificate.SharedKeys.v36921, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove203), (EN.Certificate.SharedKeys.v36992, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove178), (EN.Certificate.SharedKeys.v36921, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove216), (EN.Certificate.SharedKeys.v36992, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove238), (EN.Certificate.SharedKeys.v38077, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove204), (EN.Certificate.SharedKeys.v38116, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove180), (EN.Certificate.SharedKeys.v38631, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove227), (EN.Certificate.SharedKeys.v38692, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove189), (EN.Certificate.SharedKeys.v39642, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove209), (EN.Certificate.SharedKeys.v39747, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (EN.Certificate.SharedKeys.v39642, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove219), (EN.Certificate.SharedKeys.v39747, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove191), (EN.Certificate.SharedKeys.v40224, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove210), (EN.Certificate.SharedKeys.v40300, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40477, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove225), (EN.Certificate.SharedKeys.v40523, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove193), (EN.Certificate.SharedKeys.v40714, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove211), (EN.Certificate.SharedKeys.v40790, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40714, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove220), (EN.Certificate.SharedKeys.v40790, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40847, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40883, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09413 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-295205) 33554432, #[(⟨6, 1791, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58999, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59135, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61179, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114559, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09414, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v34759, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove226), (EN.Certificate.SharedKeys.v34844, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove181), (EN.Certificate.SharedKeys.v35234, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove205), (EN.Certificate.SharedKeys.v35422, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove182), (EN.Certificate.SharedKeys.v35234, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove217), (EN.Certificate.SharedKeys.v35422, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove183), (EN.Certificate.SharedKeys.v35971, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove206), (EN.Certificate.SharedKeys.v36113, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove184), (EN.Certificate.SharedKeys.v38624, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove224), (EN.Certificate.SharedKeys.v38685, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove185), (EN.Certificate.SharedKeys.v39632, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove207), (EN.Certificate.SharedKeys.v39737, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove186), (EN.Certificate.SharedKeys.v39632, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove218), (EN.Certificate.SharedKeys.v39737, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove187), (EN.Certificate.SharedKeys.v40216, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove208), (EN.Certificate.SharedKeys.v40292, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove188), (EN.Certificate.SharedKeys.v38631, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove227), (EN.Certificate.SharedKeys.v38692, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove189), (EN.Certificate.SharedKeys.v39642, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove209), (EN.Certificate.SharedKeys.v39747, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove190), (EN.Certificate.SharedKeys.v39642, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove219), (EN.Certificate.SharedKeys.v39747, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove191), (EN.Certificate.SharedKeys.v40224, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove210), (EN.Certificate.SharedKeys.v40300, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove192), (EN.Certificate.SharedKeys.v40477, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove225), (EN.Certificate.SharedKeys.v40523, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove193), (EN.Certificate.SharedKeys.v40714, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove211), (EN.Certificate.SharedKeys.v40790, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove194), (EN.Certificate.SharedKeys.v40714, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove220), (EN.Certificate.SharedKeys.v40790, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove195), (EN.Certificate.SharedKeys.v40847, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove212), (EN.Certificate.SharedKeys.v40883, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove196)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03692 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-213949) 8388608, #[(⟨5, 511, 0, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 511, 0, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 1791, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4095, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03695, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove133), (EN.Certificate.SharedKeys.v09424, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove158), (EN.Certificate.SharedKeys.v11665, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove151), (EN.Certificate.SharedKeys.v11665, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove136), (EN.Certificate.SharedKeys.v11921, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove137), (EN.Certificate.SharedKeys.v14094, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove159), (EN.Certificate.SharedKeys.v15323, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove153), (EN.Certificate.SharedKeys.v15323, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove140), (EN.Certificate.SharedKeys.v15726, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove141), (EN.Certificate.SharedKeys.v14201, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove160), (EN.Certificate.SharedKeys.v15336, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove155), (EN.Certificate.SharedKeys.v15336, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove144), (EN.Certificate.SharedKeys.v15731, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove145), (EN.Certificate.SharedKeys.v15564, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove161), (EN.Certificate.SharedKeys.v15860, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove157), (EN.Certificate.SharedKeys.v15860, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove148), (EN.Certificate.SharedKeys.v15909, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03692 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-205963) 33554432, #[(⟨5, 511, 0, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 511, 0, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03699, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove254), (EN.Certificate.SharedKeys.v09399, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove150), (EN.Certificate.SharedKeys.v11634, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove135), (EN.Certificate.SharedKeys.v11665, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove151), (EN.Certificate.SharedKeys.v11921, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove137), (EN.Certificate.SharedKeys.v14139, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove152), (EN.Certificate.SharedKeys.v15280, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove232), (EN.Certificate.SharedKeys.v15323, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove153), (EN.Certificate.SharedKeys.v15726, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove141), (EN.Certificate.SharedKeys.v14167, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove154), (EN.Certificate.SharedKeys.v15286, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove143), (EN.Certificate.SharedKeys.v15336, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove155), (EN.Certificate.SharedKeys.v15731, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove145), (EN.Certificate.SharedKeys.v15591, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove156), (EN.Certificate.SharedKeys.v15830, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove147), (EN.Certificate.SharedKeys.v15860, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove157), (EN.Certificate.SharedKeys.v15909, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-205963) 33554432, #[(⟨5, 511, 0, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 511, 0, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03692 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1774749) 33554432, #[(⟨5, 511, 0, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 511, 0, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 5879, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7167, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 15871, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03694, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove133), (EN.Certificate.SharedKeys.v12172, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove247), (EN.Certificate.SharedKeys.v14139, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove152), (EN.Certificate.SharedKeys.v14139, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove138), (EN.Certificate.SharedKeys.v15280, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove232), (EN.Certificate.SharedKeys.v14094, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove159), (EN.Certificate.SharedKeys.v15323, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove153), (EN.Certificate.SharedKeys.v15323, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove140), (EN.Certificate.SharedKeys.v15726, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove141), (EN.Certificate.SharedKeys.v14371, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove248), (EN.Certificate.SharedKeys.v15591, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove156), (EN.Certificate.SharedKeys.v15591, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove146), (EN.Certificate.SharedKeys.v15830, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove147), (EN.Certificate.SharedKeys.v15564, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove161), (EN.Certificate.SharedKeys.v15860, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove157), (EN.Certificate.SharedKeys.v15860, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove148), (EN.Certificate.SharedKeys.v15909, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove149)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11504
end
