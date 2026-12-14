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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows14208
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P007
public import ENReplay.Keys.P018
public import ENReplay.Keys.P022
public import ENReplay.Keys.P026
public import ENReplay.Keys.P028
public import ENReplay.Keys.P037
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P048
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P059
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P067
public import ENReplay.Keys.P069
public import ENReplay.Keys.P071
public import ENReplay.Keys.P072

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows14336

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03689 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2816263) 67108864, #[(⟨5, 511, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 511, 0, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1791, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7167, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 4095, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 15871, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8191, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03694, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove142), (EN.Certificate.SharedKeys.v09422, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove241), (EN.Certificate.SharedKeys.v11663, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove161), (EN.Certificate.SharedKeys.v11663, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove169), (EN.Certificate.SharedKeys.v11920, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove162), (EN.Certificate.SharedKeys.v14093, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove147), (EN.Certificate.SharedKeys.v15322, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove245), (EN.Certificate.SharedKeys.v15322, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove149), (EN.Certificate.SharedKeys.v15725, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove150), (EN.Certificate.SharedKeys.v14198, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove173), (EN.Certificate.SharedKeys.v15332, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove247), (EN.Certificate.SharedKeys.v15332, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove171), (EN.Certificate.SharedKeys.v15729, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove166), (EN.Certificate.SharedKeys.v15563, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove155), (EN.Certificate.SharedKeys.v15859, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove246), (EN.Certificate.SharedKeys.v15859, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove157), (EN.Certificate.SharedKeys.v15907, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03689 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1467) 16777216, #[(⟨5, 511, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 511, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1791, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03698, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove240), (EN.Certificate.SharedKeys.v09398, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove159), (EN.Certificate.SharedKeys.v11633, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove160), (EN.Certificate.SharedKeys.v11663, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove161), (EN.Certificate.SharedKeys.v11920, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove162), (EN.Certificate.SharedKeys.v14141, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove144), (EN.Certificate.SharedKeys.v15280, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove250), (EN.Certificate.SharedKeys.v15322, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove245), (EN.Certificate.SharedKeys.v15725, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove150), (EN.Certificate.SharedKeys.v14166, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove163), (EN.Certificate.SharedKeys.v15283, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove253), (EN.Certificate.SharedKeys.v15332, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove247), (EN.Certificate.SharedKeys.v15729, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove166), (EN.Certificate.SharedKeys.v15594, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove152), (EN.Certificate.SharedKeys.v15830, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove252), (EN.Certificate.SharedKeys.v15859, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove246), (EN.Certificate.SharedKeys.v15907, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1467) 16777216, #[(⟨5, 511, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 511, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1791, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03689 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-460725) 67108864, #[(⟨5, 511, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 511, 0, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5879, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8159, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 15871, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7167, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03690, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove142), (EN.Certificate.SharedKeys.v12219, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove172), (EN.Certificate.SharedKeys.v14166, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove163), (EN.Certificate.SharedKeys.v14166, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove170), (EN.Certificate.SharedKeys.v15283, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove253), (EN.Certificate.SharedKeys.v14198, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove173), (EN.Certificate.SharedKeys.v15332, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove247), (EN.Certificate.SharedKeys.v15332, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove171), (EN.Certificate.SharedKeys.v15729, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove166), (EN.Certificate.SharedKeys.v14373, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove251), (EN.Certificate.SharedKeys.v15594, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove152), (EN.Certificate.SharedKeys.v15594, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove153), (EN.Certificate.SharedKeys.v15830, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove252), (EN.Certificate.SharedKeys.v15563, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove155), (EN.Certificate.SharedKeys.v15859, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove246), (EN.Certificate.SharedKeys.v15859, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove157), (EN.Certificate.SharedKeys.v15907, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12168 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (2141) 16777216, #[(⟨6, 5879, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12173, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v21598, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove175), (EN.Certificate.SharedKeys.v23377, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove176), (EN.Certificate.SharedKeys.v23384, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove177), (EN.Certificate.SharedKeys.v31104, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (EN.Certificate.SharedKeys.v23384, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove179), (EN.Certificate.SharedKeys.v31104, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (EN.Certificate.SharedKeys.v31111, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove181), (EN.Certificate.SharedKeys.v37986, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v23429, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove183), (EN.Certificate.SharedKeys.v31194, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (EN.Certificate.SharedKeys.v31201, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (EN.Certificate.SharedKeys.v38073, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v31201, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (EN.Certificate.SharedKeys.v38073, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v38078, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43708, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v43787, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove191), (EN.Certificate.SharedKeys.v43989, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (EN.Certificate.SharedKeys.v43997, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (EN.Certificate.SharedKeys.v44249, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v43997, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (EN.Certificate.SharedKeys.v44249, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v44256, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v44586, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44065, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (EN.Certificate.SharedKeys.v44420, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44429, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44654, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44429, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44654, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44660, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44752, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12168 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-219745) 33554432, #[(⟨6, 5879, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375783, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128891, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12172, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v22618, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove207), (EN.Certificate.SharedKeys.v23377, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove176), (EN.Certificate.SharedKeys.v28970, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove208), (EN.Certificate.SharedKeys.v31104, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (EN.Certificate.SharedKeys.v28970, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove209), (EN.Certificate.SharedKeys.v31104, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (EN.Certificate.SharedKeys.v35867, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove254), (EN.Certificate.SharedKeys.v37986, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v30784, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove211), (EN.Certificate.SharedKeys.v31194, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (EN.Certificate.SharedKeys.v37933, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (EN.Certificate.SharedKeys.v38073, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v37933, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (EN.Certificate.SharedKeys.v38073, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v43685, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43708, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v38627, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove215), (EN.Certificate.SharedKeys.v43989, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (EN.Certificate.SharedKeys.v41505, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove255), (EN.Certificate.SharedKeys.v44249, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v41505, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove256), (EN.Certificate.SharedKeys.v44249, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v42899, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove257), (EN.Certificate.SharedKeys.v44586, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44348, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (EN.Certificate.SharedKeys.v44420, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44610, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44654, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44610, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (EN.Certificate.SharedKeys.v44654, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44706, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44752, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12168 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (519311) 67108864, #[(⟨6, 5879, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12171, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove223), (EN.Certificate.SharedKeys.v22625, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove258), (EN.Certificate.SharedKeys.v23384, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove177), (EN.Certificate.SharedKeys.v28970, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove208), (EN.Certificate.SharedKeys.v31104, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (EN.Certificate.SharedKeys.v28962, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove225), (EN.Certificate.SharedKeys.v31111, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove181), (EN.Certificate.SharedKeys.v35867, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove254), (EN.Certificate.SharedKeys.v37986, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v30790, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove226), (EN.Certificate.SharedKeys.v31201, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (EN.Certificate.SharedKeys.v37933, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (EN.Certificate.SharedKeys.v38073, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v37939, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove227), (EN.Certificate.SharedKeys.v38078, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43685, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43708, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v38620, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove259), (EN.Certificate.SharedKeys.v43997, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (EN.Certificate.SharedKeys.v41505, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove255), (EN.Certificate.SharedKeys.v44249, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v41496, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove229), (EN.Certificate.SharedKeys.v44256, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v42899, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove257), (EN.Certificate.SharedKeys.v44586, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44357, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (EN.Certificate.SharedKeys.v44429, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44610, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44654, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44616, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (EN.Certificate.SharedKeys.v44660, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44706, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44752, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (519311) 67108864, #[(⟨6, 5879, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12168 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (27617) 67108864, #[(⟨6, 5879, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39918, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12170, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v23176, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove232), (EN.Certificate.SharedKeys.v23429, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove183), (EN.Certificate.SharedKeys.v30784, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove211), (EN.Certificate.SharedKeys.v31194, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (EN.Certificate.SharedKeys.v30790, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove226), (EN.Certificate.SharedKeys.v31201, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (EN.Certificate.SharedKeys.v37933, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (EN.Certificate.SharedKeys.v38073, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v30790, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove233), (EN.Certificate.SharedKeys.v31201, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (EN.Certificate.SharedKeys.v37933, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (EN.Certificate.SharedKeys.v38073, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v37939, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove227), (EN.Certificate.SharedKeys.v38078, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43685, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43708, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v44041, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove234), (EN.Certificate.SharedKeys.v44065, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (EN.Certificate.SharedKeys.v44348, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (EN.Certificate.SharedKeys.v44420, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44357, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (EN.Certificate.SharedKeys.v44429, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44610, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44654, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44357, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (EN.Certificate.SharedKeys.v44429, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44610, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (EN.Certificate.SharedKeys.v44654, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44616, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (EN.Certificate.SharedKeys.v44660, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44706, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44752, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12168 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-673881) 67108864, #[(⟨6, 5879, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113640, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12169, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v37865, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove260), (EN.Certificate.SharedKeys.v43787, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove191), (EN.Certificate.SharedKeys.v38627, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove215), (EN.Certificate.SharedKeys.v43989, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (EN.Certificate.SharedKeys.v38620, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove259), (EN.Certificate.SharedKeys.v43997, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (EN.Certificate.SharedKeys.v41505, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove255), (EN.Certificate.SharedKeys.v44249, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v38620, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove261), (EN.Certificate.SharedKeys.v43997, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (EN.Certificate.SharedKeys.v41505, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove256), (EN.Certificate.SharedKeys.v44249, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v41496, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove229), (EN.Certificate.SharedKeys.v44256, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v42899, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove257), (EN.Certificate.SharedKeys.v44586, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44041, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove234), (EN.Certificate.SharedKeys.v44065, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (EN.Certificate.SharedKeys.v44348, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (EN.Certificate.SharedKeys.v44420, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44357, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (EN.Certificate.SharedKeys.v44429, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44610, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44654, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44357, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (EN.Certificate.SharedKeys.v44429, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44610, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (EN.Certificate.SharedKeys.v44654, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44616, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (EN.Certificate.SharedKeys.v44660, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44706, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44752, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03747 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-567725) 8388608, #[(⟨5, 511, 2, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 2, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5879, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 16383, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03748, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove142), (EN.Certificate.SharedKeys.v12180, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove262), (EN.Certificate.SharedKeys.v14188, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove163), (EN.Certificate.SharedKeys.v14100, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove170), (EN.Certificate.SharedKeys.v15328, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove263), (EN.Certificate.SharedKeys.v14280, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove264), (EN.Certificate.SharedKeys.v15385, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove165), (EN.Certificate.SharedKeys.v15356, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove242), (EN.Certificate.SharedKeys.v15769, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove265), (EN.Certificate.SharedKeys.v14354, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove151), (EN.Certificate.SharedKeys.v15550, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove152), (EN.Certificate.SharedKeys.v15551, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove266), (EN.Certificate.SharedKeys.v15855, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove154), (EN.Certificate.SharedKeys.v15661, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove155), (EN.Certificate.SharedKeys.v15871, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove156), (EN.Certificate.SharedKeys.v15872, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove267), (EN.Certificate.SharedKeys.v15926, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03747 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-10358743) 67108864, #[(⟨5, 511, 2, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 2, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03754, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove142), (EN.Certificate.SharedKeys.v09435, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove268), (EN.Certificate.SharedKeys.v11708, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove160), (EN.Certificate.SharedKeys.v11728, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove269), (EN.Certificate.SharedKeys.v11940, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove162), (EN.Certificate.SharedKeys.v14185, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove145), (EN.Certificate.SharedKeys.v15326, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove146), (EN.Certificate.SharedKeys.v15383, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove238), (EN.Certificate.SharedKeys.v15767, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove150), (EN.Certificate.SharedKeys.v14100, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove170), (EN.Certificate.SharedKeys.v15328, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove263), (EN.Certificate.SharedKeys.v15356, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove242), (EN.Certificate.SharedKeys.v15769, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove265), (EN.Certificate.SharedKeys.v15551, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove266), (EN.Certificate.SharedKeys.v15855, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove154), (EN.Certificate.SharedKeys.v15872, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove267), (EN.Certificate.SharedKeys.v15926, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03747 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-188967) 33554432, #[(⟨5, 511, 2, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 2, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1791, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03755, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove270), (EN.Certificate.SharedKeys.v09434, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove159), (EN.Certificate.SharedKeys.v11708, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove160), (EN.Certificate.SharedKeys.v11727, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove161), (EN.Certificate.SharedKeys.v11940, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove162), (EN.Certificate.SharedKeys.v14097, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove144), (EN.Certificate.SharedKeys.v15326, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove146), (EN.Certificate.SharedKeys.v15354, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove148), (EN.Certificate.SharedKeys.v15767, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove150), (EN.Certificate.SharedKeys.v14188, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove163), (EN.Certificate.SharedKeys.v15328, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove263), (EN.Certificate.SharedKeys.v15385, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove165), (EN.Certificate.SharedKeys.v15769, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove265), (EN.Certificate.SharedKeys.v15550, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove152), (EN.Certificate.SharedKeys.v15855, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove154), (EN.Certificate.SharedKeys.v15871, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove156), (EN.Certificate.SharedKeys.v15926, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03747 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-370389) 67108864, #[(⟨5, 511, 2, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 2, 6, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1791, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03751, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove142), (EN.Certificate.SharedKeys.v09489, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove241), (EN.Certificate.SharedKeys.v11727, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove161), (EN.Certificate.SharedKeys.v11728, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove269), (EN.Certificate.SharedKeys.v11940, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove162), (EN.Certificate.SharedKeys.v14277, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove147), (EN.Certificate.SharedKeys.v15354, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove148), (EN.Certificate.SharedKeys.v15383, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove238), (EN.Certificate.SharedKeys.v15767, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove150), (EN.Certificate.SharedKeys.v14280, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove264), (EN.Certificate.SharedKeys.v15385, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove165), (EN.Certificate.SharedKeys.v15356, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove242), (EN.Certificate.SharedKeys.v15769, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove265), (EN.Certificate.SharedKeys.v15661, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove155), (EN.Certificate.SharedKeys.v15871, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove156), (EN.Certificate.SharedKeys.v15872, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove267), (EN.Certificate.SharedKeys.v15926, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03747 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-137971) 33554432, #[(⟨5, 511, 2, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 2, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5879, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03749, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove142), (EN.Certificate.SharedKeys.v12176, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove143), (EN.Certificate.SharedKeys.v14097, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove144), (EN.Certificate.SharedKeys.v14185, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove145), (EN.Certificate.SharedKeys.v15326, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove146), (EN.Certificate.SharedKeys.v14277, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove147), (EN.Certificate.SharedKeys.v15354, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove148), (EN.Certificate.SharedKeys.v15383, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove238), (EN.Certificate.SharedKeys.v15767, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove150), (EN.Certificate.SharedKeys.v14354, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove151), (EN.Certificate.SharedKeys.v15550, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove152), (EN.Certificate.SharedKeys.v15551, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove266), (EN.Certificate.SharedKeys.v15855, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove154), (EN.Certificate.SharedKeys.v15661, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove155), (EN.Certificate.SharedKeys.v15871, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove156), (EN.Certificate.SharedKeys.v15872, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove267), (EN.Certificate.SharedKeys.v15926, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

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

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12174 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-593985) 67108864, #[(⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12180, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v21599, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove175), (EN.Certificate.SharedKeys.v23378, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove176), (EN.Certificate.SharedKeys.v23385, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove177), (EN.Certificate.SharedKeys.v31105, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (EN.Certificate.SharedKeys.v23389, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove179), (EN.Certificate.SharedKeys.v31107, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (EN.Certificate.SharedKeys.v31113, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove181), (EN.Certificate.SharedKeys.v37988, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v23426, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove183), (EN.Certificate.SharedKeys.v31192, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (EN.Certificate.SharedKeys.v31199, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (EN.Certificate.SharedKeys.v38072, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v31204, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (EN.Certificate.SharedKeys.v38074, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v38079, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43709, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v43788, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove191), (EN.Certificate.SharedKeys.v43990, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (EN.Certificate.SharedKeys.v43998, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (EN.Certificate.SharedKeys.v44250, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v44001, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (EN.Certificate.SharedKeys.v44251, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v44258, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v44587, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44063, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (EN.Certificate.SharedKeys.v44419, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44427, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44653, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44431, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44655, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44661, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44753, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14336
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14352

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12174 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-367569) 67108864, #[(⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12179, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v22619, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove207), (EN.Certificate.SharedKeys.v23378, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove176), (EN.Certificate.SharedKeys.v28971, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove208), (EN.Certificate.SharedKeys.v31105, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (EN.Certificate.SharedKeys.v28975, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove209), (EN.Certificate.SharedKeys.v31107, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (EN.Certificate.SharedKeys.v35873, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove210), (EN.Certificate.SharedKeys.v37988, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v30782, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove211), (EN.Certificate.SharedKeys.v31192, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (EN.Certificate.SharedKeys.v37932, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (EN.Certificate.SharedKeys.v38072, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v37935, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (EN.Certificate.SharedKeys.v38074, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v43686, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43709, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v38629, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove215), (EN.Certificate.SharedKeys.v43990, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (EN.Certificate.SharedKeys.v41517, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (EN.Certificate.SharedKeys.v44250, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v41519, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (EN.Certificate.SharedKeys.v44251, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v42907, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (EN.Certificate.SharedKeys.v44587, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44347, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (EN.Certificate.SharedKeys.v44419, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44609, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44653, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44611, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (EN.Certificate.SharedKeys.v44655, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44707, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44753, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12174 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-66817) 33554432, #[(⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39663, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12178, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v22632, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove224), (EN.Certificate.SharedKeys.v23385, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove177), (EN.Certificate.SharedKeys.v28971, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove208), (EN.Certificate.SharedKeys.v31105, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (EN.Certificate.SharedKeys.v28989, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove225), (EN.Certificate.SharedKeys.v31113, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove181), (EN.Certificate.SharedKeys.v35873, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove210), (EN.Certificate.SharedKeys.v37988, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v30788, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove226), (EN.Certificate.SharedKeys.v31199, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (EN.Certificate.SharedKeys.v37932, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (EN.Certificate.SharedKeys.v38072, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v37940, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove227), (EN.Certificate.SharedKeys.v38079, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43686, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43709, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v38635, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove228), (EN.Certificate.SharedKeys.v43998, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (EN.Certificate.SharedKeys.v41517, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (EN.Certificate.SharedKeys.v44250, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v41532, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove229), (EN.Certificate.SharedKeys.v44258, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v42907, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (EN.Certificate.SharedKeys.v44587, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44355, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (EN.Certificate.SharedKeys.v44427, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44609, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44653, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44617, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (EN.Certificate.SharedKeys.v44661, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44707, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44753, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12174 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-330089) 33554432, #[(⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12177, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v22646, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove244), (EN.Certificate.SharedKeys.v23389, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove179), (EN.Certificate.SharedKeys.v28975, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove209), (EN.Certificate.SharedKeys.v31107, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (EN.Certificate.SharedKeys.v28989, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove225), (EN.Certificate.SharedKeys.v31113, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove181), (EN.Certificate.SharedKeys.v35873, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove210), (EN.Certificate.SharedKeys.v37988, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v30793, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove233), (EN.Certificate.SharedKeys.v31204, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (EN.Certificate.SharedKeys.v37935, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (EN.Certificate.SharedKeys.v38074, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v37940, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove227), (EN.Certificate.SharedKeys.v38079, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43686, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43709, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v38658, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove237), (EN.Certificate.SharedKeys.v44001, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (EN.Certificate.SharedKeys.v41519, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (EN.Certificate.SharedKeys.v44251, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v41532, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove229), (EN.Certificate.SharedKeys.v44258, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v42907, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (EN.Certificate.SharedKeys.v44587, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44359, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (EN.Certificate.SharedKeys.v44431, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44611, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (EN.Certificate.SharedKeys.v44655, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44617, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (EN.Certificate.SharedKeys.v44661, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44707, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44753, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12174 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-10703) 4194304, #[(⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39918, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12176, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v23173, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove232), (EN.Certificate.SharedKeys.v23426, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove183), (EN.Certificate.SharedKeys.v30782, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove211), (EN.Certificate.SharedKeys.v31192, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (EN.Certificate.SharedKeys.v30788, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove226), (EN.Certificate.SharedKeys.v31199, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (EN.Certificate.SharedKeys.v37932, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (EN.Certificate.SharedKeys.v38072, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v30793, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove233), (EN.Certificate.SharedKeys.v31204, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (EN.Certificate.SharedKeys.v37935, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (EN.Certificate.SharedKeys.v38074, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v37940, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove227), (EN.Certificate.SharedKeys.v38079, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43686, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43709, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v44039, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove271), (EN.Certificate.SharedKeys.v44063, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (EN.Certificate.SharedKeys.v44347, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (EN.Certificate.SharedKeys.v44419, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44355, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (EN.Certificate.SharedKeys.v44427, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44609, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44653, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44359, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (EN.Certificate.SharedKeys.v44431, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44611, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (EN.Certificate.SharedKeys.v44655, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44617, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (EN.Certificate.SharedKeys.v44661, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44707, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44753, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12174 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-308937) 33554432, #[(⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113640, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12175, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v37870, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove236), (EN.Certificate.SharedKeys.v43788, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove191), (EN.Certificate.SharedKeys.v38629, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove215), (EN.Certificate.SharedKeys.v43990, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (EN.Certificate.SharedKeys.v38635, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove228), (EN.Certificate.SharedKeys.v43998, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (EN.Certificate.SharedKeys.v41517, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (EN.Certificate.SharedKeys.v44250, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v38658, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove237), (EN.Certificate.SharedKeys.v44001, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (EN.Certificate.SharedKeys.v41519, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (EN.Certificate.SharedKeys.v44251, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v41532, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove229), (EN.Certificate.SharedKeys.v44258, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v42907, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (EN.Certificate.SharedKeys.v44587, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44039, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove271), (EN.Certificate.SharedKeys.v44063, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (EN.Certificate.SharedKeys.v44347, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (EN.Certificate.SharedKeys.v44419, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44355, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (EN.Certificate.SharedKeys.v44427, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44609, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44653, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44359, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (EN.Certificate.SharedKeys.v44431, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44611, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (EN.Certificate.SharedKeys.v44655, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44617, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (EN.Certificate.SharedKeys.v44661, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44707, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44753, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12181 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1599487) 67108864, #[(⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48119, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113647, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375791, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376303, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376311, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12185, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v21600, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove175), (EN.Certificate.SharedKeys.v23397, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove176), (EN.Certificate.SharedKeys.v23397, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove177), (EN.Certificate.SharedKeys.v31123, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (EN.Certificate.SharedKeys.v23397, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove179), (EN.Certificate.SharedKeys.v31123, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (EN.Certificate.SharedKeys.v31123, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove181), (EN.Certificate.SharedKeys.v37994, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v23435, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove183), (EN.Certificate.SharedKeys.v31215, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (EN.Certificate.SharedKeys.v31215, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (EN.Certificate.SharedKeys.v38084, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v31215, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (EN.Certificate.SharedKeys.v38084, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v38084, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43710, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v43776, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove191), (EN.Certificate.SharedKeys.v44002, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (EN.Certificate.SharedKeys.v44002, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (EN.Certificate.SharedKeys.v44260, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v44002, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (EN.Certificate.SharedKeys.v44260, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v44260, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v44588, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44066, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (EN.Certificate.SharedKeys.v44433, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44433, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44664, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44433, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44664, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44664, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44754, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12181 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (1169) 8388608, #[(⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375783, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12184, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove272), (EN.Certificate.SharedKeys.v22647, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove207), (EN.Certificate.SharedKeys.v23397, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove176), (EN.Certificate.SharedKeys.v29000, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove208), (EN.Certificate.SharedKeys.v31123, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (EN.Certificate.SharedKeys.v29000, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove209), (EN.Certificate.SharedKeys.v31123, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (EN.Certificate.SharedKeys.v35880, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove210), (EN.Certificate.SharedKeys.v37994, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v30796, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove211), (EN.Certificate.SharedKeys.v31215, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (EN.Certificate.SharedKeys.v37945, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (EN.Certificate.SharedKeys.v38084, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v37945, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (EN.Certificate.SharedKeys.v38084, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v43688, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43710, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v38643, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove215), (EN.Certificate.SharedKeys.v44002, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (EN.Certificate.SharedKeys.v41543, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (EN.Certificate.SharedKeys.v44260, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v41543, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (EN.Certificate.SharedKeys.v44260, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v42913, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (EN.Certificate.SharedKeys.v44588, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44361, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (EN.Certificate.SharedKeys.v44433, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44620, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44664, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44620, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (EN.Certificate.SharedKeys.v44664, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44708, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44754, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (1169) 8388608, #[(⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375783, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def row8 : WeightedRow := ⟨mkRat (1169) 8388608, #[(⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375783, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12181 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1179151) 67108864, #[(⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39918, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48125, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113643, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375783, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376059, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376310, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376311, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12183, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v23177, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove232), (EN.Certificate.SharedKeys.v23435, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove183), (EN.Certificate.SharedKeys.v30796, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove211), (EN.Certificate.SharedKeys.v31215, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (EN.Certificate.SharedKeys.v30796, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove226), (EN.Certificate.SharedKeys.v31215, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (EN.Certificate.SharedKeys.v37945, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (EN.Certificate.SharedKeys.v38084, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v30796, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove233), (EN.Certificate.SharedKeys.v31215, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (EN.Certificate.SharedKeys.v37945, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (EN.Certificate.SharedKeys.v38084, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v37945, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove227), (EN.Certificate.SharedKeys.v38084, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43688, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43710, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v44042, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove234), (EN.Certificate.SharedKeys.v44066, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (EN.Certificate.SharedKeys.v44361, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (EN.Certificate.SharedKeys.v44433, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44361, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (EN.Certificate.SharedKeys.v44433, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44620, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44664, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44361, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (EN.Certificate.SharedKeys.v44433, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44620, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (EN.Certificate.SharedKeys.v44664, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44620, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (EN.Certificate.SharedKeys.v44664, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44708, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44754, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12181 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-198573) 8388608, #[(⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113640, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375919, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 120699, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 128891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376059, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376310, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376311, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376318, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12182, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v37852, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove236), (EN.Certificate.SharedKeys.v43776, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove191), (EN.Certificate.SharedKeys.v38643, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove215), (EN.Certificate.SharedKeys.v44002, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (EN.Certificate.SharedKeys.v38643, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove228), (EN.Certificate.SharedKeys.v44002, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (EN.Certificate.SharedKeys.v41543, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (EN.Certificate.SharedKeys.v44260, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v38643, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove237), (EN.Certificate.SharedKeys.v44002, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (EN.Certificate.SharedKeys.v41543, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (EN.Certificate.SharedKeys.v44260, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v41543, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove229), (EN.Certificate.SharedKeys.v44260, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v42913, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (EN.Certificate.SharedKeys.v44588, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44042, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove234), (EN.Certificate.SharedKeys.v44066, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (EN.Certificate.SharedKeys.v44361, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (EN.Certificate.SharedKeys.v44433, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44361, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (EN.Certificate.SharedKeys.v44433, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44620, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44664, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44361, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (EN.Certificate.SharedKeys.v44433, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44620, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (EN.Certificate.SharedKeys.v44664, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44620, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (EN.Certificate.SharedKeys.v44664, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44708, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44754, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12186 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-772431) 67108864, #[(⟨6, 5879, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375791, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376303, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12191, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v21602, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove175), (EN.Certificate.SharedKeys.v23398, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove176), (EN.Certificate.SharedKeys.v23398, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove177), (EN.Certificate.SharedKeys.v31124, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (EN.Certificate.SharedKeys.v23401, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove179), (EN.Certificate.SharedKeys.v31125, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (EN.Certificate.SharedKeys.v31125, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove181), (EN.Certificate.SharedKeys.v37995, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v23438, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove183), (EN.Certificate.SharedKeys.v31217, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (EN.Certificate.SharedKeys.v31217, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (EN.Certificate.SharedKeys.v38085, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v31221, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (EN.Certificate.SharedKeys.v38087, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v38087, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43711, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v43780, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove191), (EN.Certificate.SharedKeys.v44005, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (EN.Certificate.SharedKeys.v44005, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (EN.Certificate.SharedKeys.v44263, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v44007, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (EN.Certificate.SharedKeys.v44264, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v44264, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v44590, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44070, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (EN.Certificate.SharedKeys.v44438, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44438, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44666, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44440, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44668, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44668, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44755, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12186 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (2221) 33554432, #[(⟨6, 5879, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12190, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove243), (EN.Certificate.SharedKeys.v22626, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove207), (EN.Certificate.SharedKeys.v23398, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove176), (EN.Certificate.SharedKeys.v28963, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove208), (EN.Certificate.SharedKeys.v31124, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (EN.Certificate.SharedKeys.v28983, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove209), (EN.Certificate.SharedKeys.v31125, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (EN.Certificate.SharedKeys.v35869, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove210), (EN.Certificate.SharedKeys.v37995, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v30798, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove211), (EN.Certificate.SharedKeys.v31217, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (EN.Certificate.SharedKeys.v37946, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (EN.Certificate.SharedKeys.v38085, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v37948, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (EN.Certificate.SharedKeys.v38087, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v43689, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43711, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v38615, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove215), (EN.Certificate.SharedKeys.v44005, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (EN.Certificate.SharedKeys.v41498, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (EN.Certificate.SharedKeys.v44263, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v41510, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (EN.Certificate.SharedKeys.v44264, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v42901, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (EN.Certificate.SharedKeys.v44590, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44366, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (EN.Certificate.SharedKeys.v44438, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44622, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44666, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44624, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (EN.Certificate.SharedKeys.v44668, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44709, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44755, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (2221) 33554432, #[(⟨6, 5879, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12186 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (255747) 67108864, #[(⟨6, 5879, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375783, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128891, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12189, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v22648, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove244), (EN.Certificate.SharedKeys.v23401, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove179), (EN.Certificate.SharedKeys.v28983, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove209), (EN.Certificate.SharedKeys.v31125, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (EN.Certificate.SharedKeys.v28983, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove225), (EN.Certificate.SharedKeys.v31125, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove181), (EN.Certificate.SharedKeys.v35869, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove210), (EN.Certificate.SharedKeys.v37995, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v30802, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove233), (EN.Certificate.SharedKeys.v31221, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (EN.Certificate.SharedKeys.v37948, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (EN.Certificate.SharedKeys.v38087, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v37948, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove227), (EN.Certificate.SharedKeys.v38087, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43689, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43711, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v38645, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove237), (EN.Certificate.SharedKeys.v44007, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (EN.Certificate.SharedKeys.v41510, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (EN.Certificate.SharedKeys.v44264, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v41510, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove229), (EN.Certificate.SharedKeys.v44264, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v42901, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (EN.Certificate.SharedKeys.v44590, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44368, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (EN.Certificate.SharedKeys.v44440, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44624, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (EN.Certificate.SharedKeys.v44668, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44624, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (EN.Certificate.SharedKeys.v44668, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44709, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44755, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12186 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (10805) 4194304, #[(⟨6, 5879, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39918, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375783, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12188, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v23179, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove232), (EN.Certificate.SharedKeys.v23438, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove183), (EN.Certificate.SharedKeys.v30798, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove211), (EN.Certificate.SharedKeys.v31217, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (EN.Certificate.SharedKeys.v30798, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove226), (EN.Certificate.SharedKeys.v31217, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (EN.Certificate.SharedKeys.v37946, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (EN.Certificate.SharedKeys.v38085, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v30802, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove233), (EN.Certificate.SharedKeys.v31221, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (EN.Certificate.SharedKeys.v37948, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (EN.Certificate.SharedKeys.v38087, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v37948, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove227), (EN.Certificate.SharedKeys.v38087, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43689, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43711, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v44045, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove234), (EN.Certificate.SharedKeys.v44070, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (EN.Certificate.SharedKeys.v44366, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (EN.Certificate.SharedKeys.v44438, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44366, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (EN.Certificate.SharedKeys.v44438, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44622, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44666, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44368, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (EN.Certificate.SharedKeys.v44440, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44624, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (EN.Certificate.SharedKeys.v44668, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44624, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (EN.Certificate.SharedKeys.v44668, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44709, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44755, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows14352
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14368

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12186 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-624185) 67108864, #[(⟨6, 5879, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113640, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128891, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12187, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v37854, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove236), (EN.Certificate.SharedKeys.v43780, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove191), (EN.Certificate.SharedKeys.v38615, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove215), (EN.Certificate.SharedKeys.v44005, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (EN.Certificate.SharedKeys.v38615, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove228), (EN.Certificate.SharedKeys.v44005, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (EN.Certificate.SharedKeys.v41498, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (EN.Certificate.SharedKeys.v44263, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v38645, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove237), (EN.Certificate.SharedKeys.v44007, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (EN.Certificate.SharedKeys.v41510, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (EN.Certificate.SharedKeys.v44264, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v41510, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove229), (EN.Certificate.SharedKeys.v44264, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v42901, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (EN.Certificate.SharedKeys.v44590, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44045, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove234), (EN.Certificate.SharedKeys.v44070, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (EN.Certificate.SharedKeys.v44366, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (EN.Certificate.SharedKeys.v44438, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44366, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (EN.Certificate.SharedKeys.v44438, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44622, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44666, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44368, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (EN.Certificate.SharedKeys.v44440, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44624, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (EN.Certificate.SharedKeys.v44668, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44624, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (EN.Certificate.SharedKeys.v44668, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44709, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44755, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12192 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-224675) 33554432, #[(⟨6, 5879, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12197, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v21603, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove175), (EN.Certificate.SharedKeys.v23399, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove176), (EN.Certificate.SharedKeys.v23402, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove177), (EN.Certificate.SharedKeys.v31126, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (EN.Certificate.SharedKeys.v23402, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove179), (EN.Certificate.SharedKeys.v31126, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (EN.Certificate.SharedKeys.v31128, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove181), (EN.Certificate.SharedKeys.v37997, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v23436, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove183), (EN.Certificate.SharedKeys.v31216, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (EN.Certificate.SharedKeys.v31219, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (EN.Certificate.SharedKeys.v38086, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v31219, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (EN.Certificate.SharedKeys.v38086, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v38088, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43712, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v43781, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove191), (EN.Certificate.SharedKeys.v44006, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (EN.Certificate.SharedKeys.v44008, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (EN.Certificate.SharedKeys.v44265, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v44008, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (EN.Certificate.SharedKeys.v44265, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v44266, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v44591, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44069, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (EN.Certificate.SharedKeys.v44437, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44439, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44667, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44439, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44667, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44669, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44756, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12192 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1059649) 67108864, #[(⟨6, 5879, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375783, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128891, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12196, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v22633, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove207), (EN.Certificate.SharedKeys.v23399, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove176), (EN.Certificate.SharedKeys.v28990, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove208), (EN.Certificate.SharedKeys.v31126, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (EN.Certificate.SharedKeys.v28990, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove209), (EN.Certificate.SharedKeys.v31126, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (EN.Certificate.SharedKeys.v35879, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove210), (EN.Certificate.SharedKeys.v37997, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v30797, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove211), (EN.Certificate.SharedKeys.v31216, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (EN.Certificate.SharedKeys.v37947, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (EN.Certificate.SharedKeys.v38086, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v37947, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (EN.Certificate.SharedKeys.v38086, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v43690, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43712, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v38632, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove215), (EN.Certificate.SharedKeys.v44006, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (EN.Certificate.SharedKeys.v41534, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (EN.Certificate.SharedKeys.v44265, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v41534, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (EN.Certificate.SharedKeys.v44265, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v42912, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (EN.Certificate.SharedKeys.v44591, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44365, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (EN.Certificate.SharedKeys.v44437, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44623, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44667, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44623, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (EN.Certificate.SharedKeys.v44667, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44710, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44756, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12192 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-446357) 33554432, #[(⟨6, 5879, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12195, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove223), (EN.Certificate.SharedKeys.v22649, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove224), (EN.Certificate.SharedKeys.v23402, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove177), (EN.Certificate.SharedKeys.v28990, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove208), (EN.Certificate.SharedKeys.v31126, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (EN.Certificate.SharedKeys.v29001, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove225), (EN.Certificate.SharedKeys.v31128, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove181), (EN.Certificate.SharedKeys.v35879, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove210), (EN.Certificate.SharedKeys.v37997, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v30800, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove226), (EN.Certificate.SharedKeys.v31219, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (EN.Certificate.SharedKeys.v37947, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (EN.Certificate.SharedKeys.v38086, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v37950, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove227), (EN.Certificate.SharedKeys.v38088, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43690, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43712, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v38647, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove228), (EN.Certificate.SharedKeys.v44008, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (EN.Certificate.SharedKeys.v41534, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (EN.Certificate.SharedKeys.v44265, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v41541, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove229), (EN.Certificate.SharedKeys.v44266, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v42912, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (EN.Certificate.SharedKeys.v44591, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44367, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (EN.Certificate.SharedKeys.v44439, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44623, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44667, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44625, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (EN.Certificate.SharedKeys.v44669, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44710, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44756, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-446357) 33554432, #[(⟨6, 5879, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12192 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-59551) 16777216, #[(⟨6, 5879, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39918, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12194, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v23174, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove273), (EN.Certificate.SharedKeys.v23436, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove183), (EN.Certificate.SharedKeys.v30797, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove211), (EN.Certificate.SharedKeys.v31216, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (EN.Certificate.SharedKeys.v30800, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove226), (EN.Certificate.SharedKeys.v31219, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (EN.Certificate.SharedKeys.v37947, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (EN.Certificate.SharedKeys.v38086, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v30800, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove233), (EN.Certificate.SharedKeys.v31219, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (EN.Certificate.SharedKeys.v37947, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (EN.Certificate.SharedKeys.v38086, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v37950, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove227), (EN.Certificate.SharedKeys.v38088, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43690, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43712, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v44036, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove248), (EN.Certificate.SharedKeys.v44069, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (EN.Certificate.SharedKeys.v44365, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (EN.Certificate.SharedKeys.v44437, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44367, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (EN.Certificate.SharedKeys.v44439, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44623, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44667, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44367, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (EN.Certificate.SharedKeys.v44439, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44623, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (EN.Certificate.SharedKeys.v44667, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44625, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (EN.Certificate.SharedKeys.v44669, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44710, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44756, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12192 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (151253) 67108864, #[(⟨6, 5879, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113640, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12193, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v37856, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove236), (EN.Certificate.SharedKeys.v43781, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove191), (EN.Certificate.SharedKeys.v38632, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove215), (EN.Certificate.SharedKeys.v44006, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (EN.Certificate.SharedKeys.v38647, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove228), (EN.Certificate.SharedKeys.v44008, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (EN.Certificate.SharedKeys.v41534, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (EN.Certificate.SharedKeys.v44265, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v38647, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove237), (EN.Certificate.SharedKeys.v44008, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (EN.Certificate.SharedKeys.v41534, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (EN.Certificate.SharedKeys.v44265, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v41541, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove229), (EN.Certificate.SharedKeys.v44266, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v42912, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (EN.Certificate.SharedKeys.v44591, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44036, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove248), (EN.Certificate.SharedKeys.v44069, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (EN.Certificate.SharedKeys.v44365, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (EN.Certificate.SharedKeys.v44437, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44367, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (EN.Certificate.SharedKeys.v44439, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44623, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44667, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44367, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (EN.Certificate.SharedKeys.v44439, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44623, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove221), (EN.Certificate.SharedKeys.v44667, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove204), (EN.Certificate.SharedKeys.v44625, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove231), (EN.Certificate.SharedKeys.v44669, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove205), (EN.Certificate.SharedKeys.v44710, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44756, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03642 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-197817) 33554432, #[(⟨5, 511, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5879, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03643, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove142), (EN.Certificate.SharedKeys.v12203, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove172), (EN.Certificate.SharedKeys.v14107, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove163), (EN.Certificate.SharedKeys.v14107, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove170), (EN.Certificate.SharedKeys.v15262, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove253), (EN.Certificate.SharedKeys.v14305, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove173), (EN.Certificate.SharedKeys.v15291, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove247), (EN.Certificate.SharedKeys.v15291, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove171), (EN.Certificate.SharedKeys.v15701, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove274), (EN.Certificate.SharedKeys.v14393, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove151), (EN.Certificate.SharedKeys.v15569, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove152), (EN.Certificate.SharedKeys.v15569, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove153), (EN.Certificate.SharedKeys.v15820, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove252), (EN.Certificate.SharedKeys.v15697, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove155), (EN.Certificate.SharedKeys.v15833, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove246), (EN.Certificate.SharedKeys.v15833, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove157), (EN.Certificate.SharedKeys.v15888, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03642 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-294527) 67108864, #[(⟨5, 511, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03649, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove240), (EN.Certificate.SharedKeys.v09360, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove159), (EN.Certificate.SharedKeys.v11608, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove160), (EN.Certificate.SharedKeys.v11638, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove161), (EN.Certificate.SharedKeys.v11905, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove275), (EN.Certificate.SharedKeys.v14104, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove144), (EN.Certificate.SharedKeys.v15261, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove250), (EN.Certificate.SharedKeys.v15289, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove245), (EN.Certificate.SharedKeys.v15700, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove150), (EN.Certificate.SharedKeys.v14107, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove163), (EN.Certificate.SharedKeys.v15262, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove253), (EN.Certificate.SharedKeys.v15291, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove247), (EN.Certificate.SharedKeys.v15701, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove274), (EN.Certificate.SharedKeys.v15569, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove152), (EN.Certificate.SharedKeys.v15820, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove252), (EN.Certificate.SharedKeys.v15833, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove246), (EN.Certificate.SharedKeys.v15888, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-294527) 67108864, #[(⟨5, 511, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03642 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-723657) 67108864, #[(⟨5, 511, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 0, 0, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1791, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7167, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03646, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove142), (EN.Certificate.SharedKeys.v09458, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove241), (EN.Certificate.SharedKeys.v11638, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove161), (EN.Certificate.SharedKeys.v11638, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove169), (EN.Certificate.SharedKeys.v11905, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove275), (EN.Certificate.SharedKeys.v14303, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove147), (EN.Certificate.SharedKeys.v15289, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove245), (EN.Certificate.SharedKeys.v15289, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove149), (EN.Certificate.SharedKeys.v15700, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove150), (EN.Certificate.SharedKeys.v14305, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove173), (EN.Certificate.SharedKeys.v15291, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove247), (EN.Certificate.SharedKeys.v15291, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove171), (EN.Certificate.SharedKeys.v15701, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove274), (EN.Certificate.SharedKeys.v15697, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove155), (EN.Certificate.SharedKeys.v15833, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove246), (EN.Certificate.SharedKeys.v15833, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove157), (EN.Certificate.SharedKeys.v15888, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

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
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03642 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-110735) 33554432, #[(⟨5, 511, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5879, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8159, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03644, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove142), (EN.Certificate.SharedKeys.v12200, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove143), (EN.Certificate.SharedKeys.v14104, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove144), (EN.Certificate.SharedKeys.v14104, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove145), (EN.Certificate.SharedKeys.v15261, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove250), (EN.Certificate.SharedKeys.v14303, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove147), (EN.Certificate.SharedKeys.v15289, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove245), (EN.Certificate.SharedKeys.v15289, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove149), (EN.Certificate.SharedKeys.v15700, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove150), (EN.Certificate.SharedKeys.v14393, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove151), (EN.Certificate.SharedKeys.v15569, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove152), (EN.Certificate.SharedKeys.v15569, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove153), (EN.Certificate.SharedKeys.v15820, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove252), (EN.Certificate.SharedKeys.v15697, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove155), (EN.Certificate.SharedKeys.v15833, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove246), (EN.Certificate.SharedKeys.v15833, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove157), (EN.Certificate.SharedKeys.v15888, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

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

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12198 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-214933) 33554432, #[(⟨6, 5879, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375791, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376303, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12203, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v21604, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove175), (EN.Certificate.SharedKeys.v23403, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove176), (EN.Certificate.SharedKeys.v23403, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove177), (EN.Certificate.SharedKeys.v31129, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (EN.Certificate.SharedKeys.v23417, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove179), (EN.Certificate.SharedKeys.v31134, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (EN.Certificate.SharedKeys.v31134, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove181), (EN.Certificate.SharedKeys.v37998, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v23446, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove183), (EN.Certificate.SharedKeys.v31228, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (EN.Certificate.SharedKeys.v31228, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (EN.Certificate.SharedKeys.v38089, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v31245, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (EN.Certificate.SharedKeys.v38098, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v38098, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43713, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v43792, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove191), (EN.Certificate.SharedKeys.v44020, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (EN.Certificate.SharedKeys.v44020, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (EN.Certificate.SharedKeys.v44281, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v44029, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (EN.Certificate.SharedKeys.v44285, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v44285, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v44592, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44082, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (EN.Certificate.SharedKeys.v44463, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44463, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44670, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44471, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44673, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove276), (EN.Certificate.SharedKeys.v44673, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove277), (EN.Certificate.SharedKeys.v44757, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12198 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-123805) 16777216, #[(⟨6, 5879, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12202, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove243), (EN.Certificate.SharedKeys.v22620, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove207), (EN.Certificate.SharedKeys.v23403, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove176), (EN.Certificate.SharedKeys.v28957, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove208), (EN.Certificate.SharedKeys.v31129, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (EN.Certificate.SharedKeys.v28976, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove209), (EN.Certificate.SharedKeys.v31134, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (EN.Certificate.SharedKeys.v35863, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove210), (EN.Certificate.SharedKeys.v37998, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v30809, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove211), (EN.Certificate.SharedKeys.v31228, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (EN.Certificate.SharedKeys.v37952, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (EN.Certificate.SharedKeys.v38089, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v37966, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (EN.Certificate.SharedKeys.v38098, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v43692, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43713, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v38610, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove215), (EN.Certificate.SharedKeys.v44020, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (EN.Certificate.SharedKeys.v41491, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (EN.Certificate.SharedKeys.v44281, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v41500, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (EN.Certificate.SharedKeys.v44285, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v42895, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (EN.Certificate.SharedKeys.v44592, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44391, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (EN.Certificate.SharedKeys.v44463, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44626, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44670, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44629, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove278), (EN.Certificate.SharedKeys.v44673, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove276), (EN.Certificate.SharedKeys.v44711, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44757, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-123805) 16777216, #[(⟨6, 5879, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12198 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-138705) 33554432, #[(⟨6, 5879, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375783, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12201, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v22650, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove244), (EN.Certificate.SharedKeys.v23417, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove179), (EN.Certificate.SharedKeys.v28976, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove209), (EN.Certificate.SharedKeys.v31134, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (EN.Certificate.SharedKeys.v28976, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove225), (EN.Certificate.SharedKeys.v31134, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove181), (EN.Certificate.SharedKeys.v35863, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove210), (EN.Certificate.SharedKeys.v37998, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v30826, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove233), (EN.Certificate.SharedKeys.v31245, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (EN.Certificate.SharedKeys.v37966, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (EN.Certificate.SharedKeys.v38098, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v37966, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove227), (EN.Certificate.SharedKeys.v38098, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43692, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43713, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v38652, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove237), (EN.Certificate.SharedKeys.v44029, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (EN.Certificate.SharedKeys.v41500, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (EN.Certificate.SharedKeys.v44285, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v41500, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove229), (EN.Certificate.SharedKeys.v44285, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v42895, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (EN.Certificate.SharedKeys.v44592, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44399, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (EN.Certificate.SharedKeys.v44471, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44629, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove278), (EN.Certificate.SharedKeys.v44673, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove276), (EN.Certificate.SharedKeys.v44629, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove279), (EN.Certificate.SharedKeys.v44673, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove277), (EN.Certificate.SharedKeys.v44711, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44757, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14368
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14384

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12198 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-543689) 67108864, #[(⟨6, 5879, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39918, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375783, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12200, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v23180, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove232), (EN.Certificate.SharedKeys.v23446, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove183), (EN.Certificate.SharedKeys.v30809, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove211), (EN.Certificate.SharedKeys.v31228, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (EN.Certificate.SharedKeys.v30809, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove226), (EN.Certificate.SharedKeys.v31228, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (EN.Certificate.SharedKeys.v37952, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (EN.Certificate.SharedKeys.v38089, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v30826, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove233), (EN.Certificate.SharedKeys.v31245, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (EN.Certificate.SharedKeys.v37966, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (EN.Certificate.SharedKeys.v38098, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v37966, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove227), (EN.Certificate.SharedKeys.v38098, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43692, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43713, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v44048, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove248), (EN.Certificate.SharedKeys.v44082, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (EN.Certificate.SharedKeys.v44391, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (EN.Certificate.SharedKeys.v44463, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44391, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (EN.Certificate.SharedKeys.v44463, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44626, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44670, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44399, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (EN.Certificate.SharedKeys.v44471, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44629, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove278), (EN.Certificate.SharedKeys.v44673, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove276), (EN.Certificate.SharedKeys.v44629, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove279), (EN.Certificate.SharedKeys.v44673, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove277), (EN.Certificate.SharedKeys.v44711, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44757, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12198 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1670155) 67108864, #[(⟨6, 5879, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113640, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12199, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v37861, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove236), (EN.Certificate.SharedKeys.v43792, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove191), (EN.Certificate.SharedKeys.v38610, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove215), (EN.Certificate.SharedKeys.v44020, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (EN.Certificate.SharedKeys.v38610, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove228), (EN.Certificate.SharedKeys.v44020, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (EN.Certificate.SharedKeys.v41491, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (EN.Certificate.SharedKeys.v44281, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v38652, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove237), (EN.Certificate.SharedKeys.v44029, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (EN.Certificate.SharedKeys.v41500, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (EN.Certificate.SharedKeys.v44285, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v41500, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove229), (EN.Certificate.SharedKeys.v44285, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v42895, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (EN.Certificate.SharedKeys.v44592, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44048, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove248), (EN.Certificate.SharedKeys.v44082, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (EN.Certificate.SharedKeys.v44391, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (EN.Certificate.SharedKeys.v44463, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44391, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (EN.Certificate.SharedKeys.v44463, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44626, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove220), (EN.Certificate.SharedKeys.v44670, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove202), (EN.Certificate.SharedKeys.v44399, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (EN.Certificate.SharedKeys.v44471, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44629, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove278), (EN.Certificate.SharedKeys.v44673, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove276), (EN.Certificate.SharedKeys.v44629, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove279), (EN.Certificate.SharedKeys.v44673, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove277), (EN.Certificate.SharedKeys.v44711, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44757, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03654 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-660833) 67108864, #[(⟨5, 511, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5879, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7167, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 15871, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 15871, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03655, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove142), (EN.Certificate.SharedKeys.v12209, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove172), (EN.Certificate.SharedKeys.v14113, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove163), (EN.Certificate.SharedKeys.v14155, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove170), (EN.Certificate.SharedKeys.v15267, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove253), (EN.Certificate.SharedKeys.v14155, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove173), (EN.Certificate.SharedKeys.v15267, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove247), (EN.Certificate.SharedKeys.v15317, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove171), (EN.Certificate.SharedKeys.v15706, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove274), (EN.Certificate.SharedKeys.v14398, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove151), (EN.Certificate.SharedKeys.v15574, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove152), (EN.Certificate.SharedKeys.v15607, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove153), (EN.Certificate.SharedKeys.v15823, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove252), (EN.Certificate.SharedKeys.v15607, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove155), (EN.Certificate.SharedKeys.v15823, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove246), (EN.Certificate.SharedKeys.v15849, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove157), (EN.Certificate.SharedKeys.v15892, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03654 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-109701) 16777216, #[(⟨5, 511, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7167, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 4095, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 15871, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8191, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03662, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove142), (EN.Certificate.SharedKeys.v09366, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove159), (EN.Certificate.SharedKeys.v11613, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove160), (EN.Certificate.SharedKeys.v11613, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove161), (EN.Certificate.SharedKeys.v11909, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove275), (EN.Certificate.SharedKeys.v14111, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove144), (EN.Certificate.SharedKeys.v15265, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove250), (EN.Certificate.SharedKeys.v15265, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove245), (EN.Certificate.SharedKeys.v15705, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove150), (EN.Certificate.SharedKeys.v14113, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove163), (EN.Certificate.SharedKeys.v15267, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove253), (EN.Certificate.SharedKeys.v15267, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove247), (EN.Certificate.SharedKeys.v15706, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove274), (EN.Certificate.SharedKeys.v15574, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove152), (EN.Certificate.SharedKeys.v15823, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove252), (EN.Certificate.SharedKeys.v15823, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove246), (EN.Certificate.SharedKeys.v15892, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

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
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03654 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1072061) 67108864, #[(⟨5, 511, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1791, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03658, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove167), (EN.Certificate.SharedKeys.v09384, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove168), (EN.Certificate.SharedKeys.v11613, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove160), (EN.Certificate.SharedKeys.v11657, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove169), (EN.Certificate.SharedKeys.v11909, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove275), (EN.Certificate.SharedKeys.v14152, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove145), (EN.Certificate.SharedKeys.v15265, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove250), (EN.Certificate.SharedKeys.v15315, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove149), (EN.Certificate.SharedKeys.v15705, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove150), (EN.Certificate.SharedKeys.v14155, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove170), (EN.Certificate.SharedKeys.v15267, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove253), (EN.Certificate.SharedKeys.v15317, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove171), (EN.Certificate.SharedKeys.v15706, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove274), (EN.Certificate.SharedKeys.v15607, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove153), (EN.Certificate.SharedKeys.v15823, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove252), (EN.Certificate.SharedKeys.v15849, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove157), (EN.Certificate.SharedKeys.v15892, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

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

noncomputable def row5 : WeightedRow := ⟨mkRat (-1072061) 67108864, #[(⟨5, 511, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1791, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03654 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-81763) 4194304, #[(⟨5, 511, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 0, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5879, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8159, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 15871, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7167, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03656, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove142), (EN.Certificate.SharedKeys.v12206, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove143), (EN.Certificate.SharedKeys.v14111, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove144), (EN.Certificate.SharedKeys.v14152, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove145), (EN.Certificate.SharedKeys.v15265, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove250), (EN.Certificate.SharedKeys.v14152, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove147), (EN.Certificate.SharedKeys.v15265, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove245), (EN.Certificate.SharedKeys.v15315, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove149), (EN.Certificate.SharedKeys.v15705, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove150), (EN.Certificate.SharedKeys.v14398, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove151), (EN.Certificate.SharedKeys.v15574, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove152), (EN.Certificate.SharedKeys.v15607, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove153), (EN.Certificate.SharedKeys.v15823, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove252), (EN.Certificate.SharedKeys.v15607, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove155), (EN.Certificate.SharedKeys.v15823, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove246), (EN.Certificate.SharedKeys.v15849, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove157), (EN.Certificate.SharedKeys.v15892, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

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

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12204 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-133581) 16777216, #[(⟨6, 5879, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12209, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v21605, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove175), (EN.Certificate.SharedKeys.v23404, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove176), (EN.Certificate.SharedKeys.v23407, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove177), (EN.Certificate.SharedKeys.v31130, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (EN.Certificate.SharedKeys.v23407, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove179), (EN.Certificate.SharedKeys.v31130, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (EN.Certificate.SharedKeys.v31137, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove181), (EN.Certificate.SharedKeys.v37999, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v23447, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove183), (EN.Certificate.SharedKeys.v31229, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (EN.Certificate.SharedKeys.v31234, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (EN.Certificate.SharedKeys.v38091, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v31234, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (EN.Certificate.SharedKeys.v38091, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v38100, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43714, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v43793, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove191), (EN.Certificate.SharedKeys.v44021, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (EN.Certificate.SharedKeys.v44023, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (EN.Certificate.SharedKeys.v44282, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v44023, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (EN.Certificate.SharedKeys.v44282, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v44287, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v44593, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44083, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (EN.Certificate.SharedKeys.v44464, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44467, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44671, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove280), (EN.Certificate.SharedKeys.v44467, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44671, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove276), (EN.Certificate.SharedKeys.v44675, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove277), (EN.Certificate.SharedKeys.v44758, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12204 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-12633) 33554432, #[(⟨6, 5879, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375783, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128891, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12208, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v22621, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove207), (EN.Certificate.SharedKeys.v23404, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove176), (EN.Certificate.SharedKeys.v28959, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove208), (EN.Certificate.SharedKeys.v31130, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (EN.Certificate.SharedKeys.v28959, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove209), (EN.Certificate.SharedKeys.v31130, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove180), (EN.Certificate.SharedKeys.v35864, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove210), (EN.Certificate.SharedKeys.v37999, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v30810, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove211), (EN.Certificate.SharedKeys.v31229, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (EN.Certificate.SharedKeys.v37954, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (EN.Certificate.SharedKeys.v38091, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v37954, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (EN.Certificate.SharedKeys.v38091, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v43693, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43714, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v38611, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove215), (EN.Certificate.SharedKeys.v44021, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (EN.Certificate.SharedKeys.v41492, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (EN.Certificate.SharedKeys.v44282, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v41492, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (EN.Certificate.SharedKeys.v44282, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v42896, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (EN.Certificate.SharedKeys.v44593, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44392, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (EN.Certificate.SharedKeys.v44464, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44627, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove281), (EN.Certificate.SharedKeys.v44671, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove280), (EN.Certificate.SharedKeys.v44627, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove278), (EN.Certificate.SharedKeys.v44671, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove276), (EN.Certificate.SharedKeys.v44712, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44758, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12204 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (49225) 8388608, #[(⟨6, 5879, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12207, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove223), (EN.Certificate.SharedKeys.v22627, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove224), (EN.Certificate.SharedKeys.v23407, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove177), (EN.Certificate.SharedKeys.v28959, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove208), (EN.Certificate.SharedKeys.v31130, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove178), (EN.Certificate.SharedKeys.v28979, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove225), (EN.Certificate.SharedKeys.v31137, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove181), (EN.Certificate.SharedKeys.v35864, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove210), (EN.Certificate.SharedKeys.v37999, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove182), (EN.Certificate.SharedKeys.v30815, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove226), (EN.Certificate.SharedKeys.v31234, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (EN.Certificate.SharedKeys.v37954, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (EN.Certificate.SharedKeys.v38091, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v37968, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove227), (EN.Certificate.SharedKeys.v38100, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43693, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43714, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v38617, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove228), (EN.Certificate.SharedKeys.v44023, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (EN.Certificate.SharedKeys.v41492, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (EN.Certificate.SharedKeys.v44282, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v41504, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove229), (EN.Certificate.SharedKeys.v44287, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v42896, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (EN.Certificate.SharedKeys.v44593, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44395, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (EN.Certificate.SharedKeys.v44467, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44627, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove281), (EN.Certificate.SharedKeys.v44671, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove280), (EN.Certificate.SharedKeys.v44631, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove279), (EN.Certificate.SharedKeys.v44675, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove277), (EN.Certificate.SharedKeys.v44712, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44758, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (49225) 8388608, #[(⟨6, 5879, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12204 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-684537) 67108864, #[(⟨6, 5879, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39918, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12206, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v23181, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove232), (EN.Certificate.SharedKeys.v23447, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove183), (EN.Certificate.SharedKeys.v30810, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove211), (EN.Certificate.SharedKeys.v31229, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove184), (EN.Certificate.SharedKeys.v30815, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove226), (EN.Certificate.SharedKeys.v31234, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove185), (EN.Certificate.SharedKeys.v37954, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove212), (EN.Certificate.SharedKeys.v38091, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove186), (EN.Certificate.SharedKeys.v30815, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove233), (EN.Certificate.SharedKeys.v31234, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove187), (EN.Certificate.SharedKeys.v37954, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove213), (EN.Certificate.SharedKeys.v38091, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove188), (EN.Certificate.SharedKeys.v37968, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove227), (EN.Certificate.SharedKeys.v38100, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove189), (EN.Certificate.SharedKeys.v43693, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove214), (EN.Certificate.SharedKeys.v43714, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove190), (EN.Certificate.SharedKeys.v44049, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove248), (EN.Certificate.SharedKeys.v44083, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (EN.Certificate.SharedKeys.v44392, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (EN.Certificate.SharedKeys.v44464, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44395, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (EN.Certificate.SharedKeys.v44467, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44627, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove281), (EN.Certificate.SharedKeys.v44671, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove280), (EN.Certificate.SharedKeys.v44395, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (EN.Certificate.SharedKeys.v44467, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44627, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove278), (EN.Certificate.SharedKeys.v44671, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove276), (EN.Certificate.SharedKeys.v44631, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove279), (EN.Certificate.SharedKeys.v44675, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove277), (EN.Certificate.SharedKeys.v44712, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44758, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12204 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-746725) 67108864, #[(⟨6, 5879, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113640, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12205, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove174), (EN.Certificate.SharedKeys.v37862, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove236), (EN.Certificate.SharedKeys.v43793, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove191), (EN.Certificate.SharedKeys.v38611, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove215), (EN.Certificate.SharedKeys.v44021, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove192), (EN.Certificate.SharedKeys.v38617, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove228), (EN.Certificate.SharedKeys.v44023, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove193), (EN.Certificate.SharedKeys.v41492, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove216), (EN.Certificate.SharedKeys.v44282, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove194), (EN.Certificate.SharedKeys.v38617, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove237), (EN.Certificate.SharedKeys.v44023, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove195), (EN.Certificate.SharedKeys.v41492, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove217), (EN.Certificate.SharedKeys.v44282, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove196), (EN.Certificate.SharedKeys.v41504, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove229), (EN.Certificate.SharedKeys.v44287, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove197), (EN.Certificate.SharedKeys.v42896, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove218), (EN.Certificate.SharedKeys.v44593, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove198), (EN.Certificate.SharedKeys.v44049, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove248), (EN.Certificate.SharedKeys.v44083, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove199), (EN.Certificate.SharedKeys.v44392, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove219), (EN.Certificate.SharedKeys.v44464, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove200), (EN.Certificate.SharedKeys.v44395, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove230), (EN.Certificate.SharedKeys.v44467, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove201), (EN.Certificate.SharedKeys.v44627, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove281), (EN.Certificate.SharedKeys.v44671, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove280), (EN.Certificate.SharedKeys.v44395, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove235), (EN.Certificate.SharedKeys.v44467, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove203), (EN.Certificate.SharedKeys.v44627, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove278), (EN.Certificate.SharedKeys.v44671, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove276), (EN.Certificate.SharedKeys.v44631, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove279), (EN.Certificate.SharedKeys.v44675, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove277), (EN.Certificate.SharedKeys.v44712, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove222), (EN.Certificate.SharedKeys.v44758, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove206)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03666 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-601979) 33554432, #[(⟨5, 511, 0, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 0, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5879, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 15871, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03667, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove142), (EN.Certificate.SharedKeys.v12216, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove172), (EN.Certificate.SharedKeys.v14120, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove163), (EN.Certificate.SharedKeys.v14162, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove170), (EN.Certificate.SharedKeys.v15275, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove164), (EN.Certificate.SharedKeys.v14312, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove173), (EN.Certificate.SharedKeys.v15310, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove247), (EN.Certificate.SharedKeys.v15348, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove171), (EN.Certificate.SharedKeys.v15718, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove274), (EN.Certificate.SharedKeys.v14366, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove151), (EN.Certificate.SharedKeys.v15524, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove152), (EN.Certificate.SharedKeys.v15586, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove153), (EN.Certificate.SharedKeys.v15824, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove154), (EN.Certificate.SharedKeys.v15674, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove155), (EN.Certificate.SharedKeys.v15844, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove246), (EN.Certificate.SharedKeys.v15862, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove157), (EN.Certificate.SharedKeys.v15897, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03666 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-48447) 8388608, #[(⟨5, 511, 0, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 0, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03681, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove142), (EN.Certificate.SharedKeys.v09371, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove159), (EN.Certificate.SharedKeys.v11619, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove160), (EN.Certificate.SharedKeys.v11644, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove161), (EN.Certificate.SharedKeys.v11913, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove275), (EN.Certificate.SharedKeys.v14059, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove144), (EN.Certificate.SharedKeys.v15266, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove146), (EN.Certificate.SharedKeys.v15296, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove245), (EN.Certificate.SharedKeys.v15710, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove150), (EN.Certificate.SharedKeys.v14120, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove163), (EN.Certificate.SharedKeys.v15275, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove164), (EN.Certificate.SharedKeys.v15310, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove247), (EN.Certificate.SharedKeys.v15718, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove274), (EN.Certificate.SharedKeys.v15524, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove152), (EN.Certificate.SharedKeys.v15824, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove154), (EN.Certificate.SharedKeys.v15844, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove246), (EN.Certificate.SharedKeys.v15897, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03666 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-117081) 67108864, #[(⟨5, 511, 0, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 0, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03676, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove142), (EN.Certificate.SharedKeys.v09390, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove168), (EN.Certificate.SharedKeys.v11619, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove160), (EN.Certificate.SharedKeys.v11675, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove169), (EN.Certificate.SharedKeys.v11913, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove275), (EN.Certificate.SharedKeys.v14131, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove145), (EN.Certificate.SharedKeys.v15266, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove146), (EN.Certificate.SharedKeys.v15339, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove149), (EN.Certificate.SharedKeys.v15710, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove150), (EN.Certificate.SharedKeys.v14162, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove170), (EN.Certificate.SharedKeys.v15275, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove164), (EN.Certificate.SharedKeys.v15348, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove171), (EN.Certificate.SharedKeys.v15718, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove274), (EN.Certificate.SharedKeys.v15586, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove153), (EN.Certificate.SharedKeys.v15824, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove154), (EN.Certificate.SharedKeys.v15862, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove157), (EN.Certificate.SharedKeys.v15897, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove158)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14384
end
