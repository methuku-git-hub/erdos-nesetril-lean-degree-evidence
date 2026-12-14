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
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayCompact.Counts6Part019
public import EN.Certificate.ReplayDegreeMaskMoves.Rows14400
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P008
public import ENReplay.Keys.P022
public import ENReplay.Keys.P026
public import ENReplay.Keys.P028
public import ENReplay.Keys.P037
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P062
public import ENReplay.Keys.P071
public import ENReplay.Keys.P072

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows14464

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12245 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-403179) 67108864, #[(⟨6, 5887, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48127, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113647, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113663, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375791, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376063, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376318, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376319, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376830, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12248, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (EN.Certificate.SharedKeys.v23184, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove187), (EN.Certificate.SharedKeys.v23451, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove156), (EN.Certificate.SharedKeys.v30830, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove188), (EN.Certificate.SharedKeys.v31250, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove158), (EN.Certificate.SharedKeys.v30830, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove189), (EN.Certificate.SharedKeys.v31250, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove160), (EN.Certificate.SharedKeys.v37982, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove190), (EN.Certificate.SharedKeys.v38109, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove162), (EN.Certificate.SharedKeys.v30830, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove191), (EN.Certificate.SharedKeys.v31250, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove164), (EN.Certificate.SharedKeys.v37982, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove192), (EN.Certificate.SharedKeys.v38109, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove166), (EN.Certificate.SharedKeys.v37982, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove193), (EN.Certificate.SharedKeys.v38109, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove168), (EN.Certificate.SharedKeys.v43705, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove194), (EN.Certificate.SharedKeys.v43722, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove170), (EN.Certificate.SharedKeys.v44086, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove221), (EN.Certificate.SharedKeys.v44116, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove172), (EN.Certificate.SharedKeys.v44475, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove196), (EN.Certificate.SharedKeys.v44530, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (EN.Certificate.SharedKeys.v44475, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove197), (EN.Certificate.SharedKeys.v44530, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (EN.Certificate.SharedKeys.v44682, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove198), (EN.Certificate.SharedKeys.v44728, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44475, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove199), (EN.Certificate.SharedKeys.v44530, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove180), (EN.Certificate.SharedKeys.v44682, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove200), (EN.Certificate.SharedKeys.v44728, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (EN.Certificate.SharedKeys.v44682, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove201), (EN.Certificate.SharedKeys.v44728, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (EN.Certificate.SharedKeys.v44765, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove202), (EN.Certificate.SharedKeys.v44783, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12245 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-41883) 67108864, #[(⟨6, 5887, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39919, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12247, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove203), (EN.Certificate.SharedKeys.v23188, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove204), (EN.Certificate.SharedKeys.v23458, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove157), (EN.Certificate.SharedKeys.v30830, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove188), (EN.Certificate.SharedKeys.v31250, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove158), (EN.Certificate.SharedKeys.v30839, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove205), (EN.Certificate.SharedKeys.v31260, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove161), (EN.Certificate.SharedKeys.v37982, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove190), (EN.Certificate.SharedKeys.v38109, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove162), (EN.Certificate.SharedKeys.v30839, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove206), (EN.Certificate.SharedKeys.v31260, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove165), (EN.Certificate.SharedKeys.v37982, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove192), (EN.Certificate.SharedKeys.v38109, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove166), (EN.Certificate.SharedKeys.v37990, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove207), (EN.Certificate.SharedKeys.v38116, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove169), (EN.Certificate.SharedKeys.v43705, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove194), (EN.Certificate.SharedKeys.v43722, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove170), (EN.Certificate.SharedKeys.v44091, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove208), (EN.Certificate.SharedKeys.v44123, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove173), (EN.Certificate.SharedKeys.v44475, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove196), (EN.Certificate.SharedKeys.v44530, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (EN.Certificate.SharedKeys.v44485, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove209), (EN.Certificate.SharedKeys.v44540, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove177), (EN.Certificate.SharedKeys.v44682, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove198), (EN.Certificate.SharedKeys.v44728, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44485, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove210), (EN.Certificate.SharedKeys.v44540, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove181), (EN.Certificate.SharedKeys.v44682, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove200), (EN.Certificate.SharedKeys.v44728, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (EN.Certificate.SharedKeys.v44691, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove211), (EN.Certificate.SharedKeys.v44737, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove185), (EN.Certificate.SharedKeys.v44765, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove202), (EN.Certificate.SharedKeys.v44783, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-41883) 67108864, #[(⟨6, 5887, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39919, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def row3 : WeightedRow := ⟨mkRat (-41883) 67108864, #[(⟨6, 5887, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39919, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12245 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-109659) 4194304, #[(⟨6, 5887, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 375777, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375871, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375935, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376062, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376063, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376062, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376063, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376318, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376319, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376318, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12246, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (EN.Certificate.SharedKeys.v43646, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove212), (EN.Certificate.SharedKeys.v43799, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove171), (EN.Certificate.SharedKeys.v44086, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove221), (EN.Certificate.SharedKeys.v44116, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove172), (EN.Certificate.SharedKeys.v44091, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove208), (EN.Certificate.SharedKeys.v44123, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove173), (EN.Certificate.SharedKeys.v44475, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove196), (EN.Certificate.SharedKeys.v44530, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (EN.Certificate.SharedKeys.v44091, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove213), (EN.Certificate.SharedKeys.v44123, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove175), (EN.Certificate.SharedKeys.v44475, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove197), (EN.Certificate.SharedKeys.v44530, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (EN.Certificate.SharedKeys.v44485, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove209), (EN.Certificate.SharedKeys.v44540, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove177), (EN.Certificate.SharedKeys.v44682, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove198), (EN.Certificate.SharedKeys.v44728, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44091, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove214), (EN.Certificate.SharedKeys.v44123, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove179), (EN.Certificate.SharedKeys.v44475, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove199), (EN.Certificate.SharedKeys.v44530, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove180), (EN.Certificate.SharedKeys.v44485, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove210), (EN.Certificate.SharedKeys.v44540, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove181), (EN.Certificate.SharedKeys.v44682, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove200), (EN.Certificate.SharedKeys.v44728, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (EN.Certificate.SharedKeys.v44485, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove215), (EN.Certificate.SharedKeys.v44540, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove183), (EN.Certificate.SharedKeys.v44682, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove201), (EN.Certificate.SharedKeys.v44728, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (EN.Certificate.SharedKeys.v44691, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove211), (EN.Certificate.SharedKeys.v44737, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove185), (EN.Certificate.SharedKeys.v44765, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove202), (EN.Certificate.SharedKeys.v44783, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03771 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-238419) 16777216, #[(⟨5, 1023, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 1023, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 5887, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 32767, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03773, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove125), (EN.Certificate.SharedKeys.v12255, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove151), (EN.Certificate.SharedKeys.v14407, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove143), (EN.Certificate.SharedKeys.v14441, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove128), (EN.Certificate.SharedKeys.v15707, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove129), (EN.Certificate.SharedKeys.v14459, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove152), (EN.Certificate.SharedKeys.v15714, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove145), (EN.Certificate.SharedKeys.v15760, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove132), (EN.Certificate.SharedKeys.v15894, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove133), (EN.Certificate.SharedKeys.v14459, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove153), (EN.Certificate.SharedKeys.v15714, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove147), (EN.Certificate.SharedKeys.v15760, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove136), (EN.Certificate.SharedKeys.v15894, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove137), (EN.Certificate.SharedKeys.v15778, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove154), (EN.Certificate.SharedKeys.v15900, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove149), (EN.Certificate.SharedKeys.v15924, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove140), (EN.Certificate.SharedKeys.v15934, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove141)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03771 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1098799) 67108864, #[(⟨5, 1023, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 1023, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8191, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 16383, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 32767, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03777, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove125), (EN.Certificate.SharedKeys.v12243, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (EN.Certificate.SharedKeys.v14406, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove127), (EN.Certificate.SharedKeys.v14407, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove143), (EN.Certificate.SharedKeys.v15707, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove129), (EN.Certificate.SharedKeys.v14428, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove144), (EN.Certificate.SharedKeys.v15712, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove131), (EN.Certificate.SharedKeys.v15714, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove145), (EN.Certificate.SharedKeys.v15894, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove133), (EN.Certificate.SharedKeys.v14428, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove146), (EN.Certificate.SharedKeys.v15712, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove135), (EN.Certificate.SharedKeys.v15714, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove147), (EN.Certificate.SharedKeys.v15894, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove137), (EN.Certificate.SharedKeys.v15746, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove148), (EN.Certificate.SharedKeys.v15898, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove139), (EN.Certificate.SharedKeys.v15900, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove149), (EN.Certificate.SharedKeys.v15934, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove141)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03771 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-355569) 33554432, #[(⟨5, 1023, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 1023, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8191, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 16383, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 32767, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03774, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove125), (EN.Certificate.SharedKeys.v12253, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove126), (EN.Certificate.SharedKeys.v14406, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove127), (EN.Certificate.SharedKeys.v14441, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove128), (EN.Certificate.SharedKeys.v15707, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove129), (EN.Certificate.SharedKeys.v14456, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove130), (EN.Certificate.SharedKeys.v15712, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove131), (EN.Certificate.SharedKeys.v15760, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove132), (EN.Certificate.SharedKeys.v15894, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove133), (EN.Certificate.SharedKeys.v14456, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove134), (EN.Certificate.SharedKeys.v15712, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove135), (EN.Certificate.SharedKeys.v15760, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove136), (EN.Certificate.SharedKeys.v15894, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove137), (EN.Certificate.SharedKeys.v15775, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove138), (EN.Certificate.SharedKeys.v15898, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove139), (EN.Certificate.SharedKeys.v15924, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove140), (EN.Certificate.SharedKeys.v15934, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove141)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03771 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-327687) 16777216, #[(⟨5, 1023, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 1023, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 5887, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 16383, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 32767, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03772, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove217), (EN.Certificate.SharedKeys.v12279, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove218), (EN.Certificate.SharedKeys.v14428, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove144), (EN.Certificate.SharedKeys.v14456, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove130), (EN.Certificate.SharedKeys.v15712, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove131), (EN.Certificate.SharedKeys.v14459, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove152), (EN.Certificate.SharedKeys.v15714, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove145), (EN.Certificate.SharedKeys.v15760, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove132), (EN.Certificate.SharedKeys.v15894, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove133), (EN.Certificate.SharedKeys.v14488, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove219), (EN.Certificate.SharedKeys.v15746, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove148), (EN.Certificate.SharedKeys.v15775, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove138), (EN.Certificate.SharedKeys.v15898, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove139), (EN.Certificate.SharedKeys.v15778, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove154), (EN.Certificate.SharedKeys.v15900, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove149), (EN.Certificate.SharedKeys.v15924, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove140), (EN.Certificate.SharedKeys.v15934, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove141)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-327687) 16777216, #[(⟨5, 1023, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 1023, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 5887, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 16383, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 32767, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12250 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-323235) 67108864, #[(⟨6, 5887, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375871, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12255, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (EN.Certificate.SharedKeys.v21613, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove155), (EN.Certificate.SharedKeys.v23452, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove156), (EN.Certificate.SharedKeys.v23459, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove157), (EN.Certificate.SharedKeys.v31251, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove158), (EN.Certificate.SharedKeys.v23462, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove159), (EN.Certificate.SharedKeys.v31252, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove160), (EN.Certificate.SharedKeys.v31262, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove161), (EN.Certificate.SharedKeys.v38110, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove162), (EN.Certificate.SharedKeys.v23462, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove163), (EN.Certificate.SharedKeys.v31252, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove164), (EN.Certificate.SharedKeys.v31262, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove165), (EN.Certificate.SharedKeys.v38110, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove166), (EN.Certificate.SharedKeys.v31265, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove167), (EN.Certificate.SharedKeys.v38111, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove168), (EN.Certificate.SharedKeys.v38118, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove169), (EN.Certificate.SharedKeys.v43723, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove170), (EN.Certificate.SharedKeys.v43806, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove171), (EN.Certificate.SharedKeys.v44119, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove172), (EN.Certificate.SharedKeys.v44126, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove173), (EN.Certificate.SharedKeys.v44534, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (EN.Certificate.SharedKeys.v44128, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove175), (EN.Certificate.SharedKeys.v44535, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (EN.Certificate.SharedKeys.v44544, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove177), (EN.Certificate.SharedKeys.v44732, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44128, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove179), (EN.Certificate.SharedKeys.v44535, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove180), (EN.Certificate.SharedKeys.v44544, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove181), (EN.Certificate.SharedKeys.v44732, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (EN.Certificate.SharedKeys.v44546, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove183), (EN.Certificate.SharedKeys.v44733, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (EN.Certificate.SharedKeys.v44741, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove185), (EN.Certificate.SharedKeys.v44787, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12250 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (8787) 16777216, #[(⟨6, 5887, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12254, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (EN.Certificate.SharedKeys.v23183, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove225), (EN.Certificate.SharedKeys.v23452, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove156), (EN.Certificate.SharedKeys.v30831, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove188), (EN.Certificate.SharedKeys.v31251, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove158), (EN.Certificate.SharedKeys.v30832, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove189), (EN.Certificate.SharedKeys.v31252, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove160), (EN.Certificate.SharedKeys.v37983, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove190), (EN.Certificate.SharedKeys.v38110, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove162), (EN.Certificate.SharedKeys.v30832, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove191), (EN.Certificate.SharedKeys.v31252, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove164), (EN.Certificate.SharedKeys.v37983, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove192), (EN.Certificate.SharedKeys.v38110, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove166), (EN.Certificate.SharedKeys.v37984, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove193), (EN.Certificate.SharedKeys.v38111, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove168), (EN.Certificate.SharedKeys.v43706, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove194), (EN.Certificate.SharedKeys.v43723, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove170), (EN.Certificate.SharedKeys.v44085, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove195), (EN.Certificate.SharedKeys.v44119, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove172), (EN.Certificate.SharedKeys.v44479, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove196), (EN.Certificate.SharedKeys.v44534, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (EN.Certificate.SharedKeys.v44480, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove197), (EN.Certificate.SharedKeys.v44535, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (EN.Certificate.SharedKeys.v44686, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove198), (EN.Certificate.SharedKeys.v44732, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44480, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove199), (EN.Certificate.SharedKeys.v44535, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove180), (EN.Certificate.SharedKeys.v44686, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove200), (EN.Certificate.SharedKeys.v44732, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (EN.Certificate.SharedKeys.v44687, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove201), (EN.Certificate.SharedKeys.v44733, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (EN.Certificate.SharedKeys.v44769, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove202), (EN.Certificate.SharedKeys.v44787, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12250 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-159861) 67108864, #[(⟨6, 5887, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39919, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12253, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (EN.Certificate.SharedKeys.v23189, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove204), (EN.Certificate.SharedKeys.v23459, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove157), (EN.Certificate.SharedKeys.v30831, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove188), (EN.Certificate.SharedKeys.v31251, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove158), (EN.Certificate.SharedKeys.v30841, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove205), (EN.Certificate.SharedKeys.v31262, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove161), (EN.Certificate.SharedKeys.v37983, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove190), (EN.Certificate.SharedKeys.v38110, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove162), (EN.Certificate.SharedKeys.v30841, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove206), (EN.Certificate.SharedKeys.v31262, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove165), (EN.Certificate.SharedKeys.v37983, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove192), (EN.Certificate.SharedKeys.v38110, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove166), (EN.Certificate.SharedKeys.v37992, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove207), (EN.Certificate.SharedKeys.v38118, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove169), (EN.Certificate.SharedKeys.v43706, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove194), (EN.Certificate.SharedKeys.v43723, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove170), (EN.Certificate.SharedKeys.v44094, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove226), (EN.Certificate.SharedKeys.v44126, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove173), (EN.Certificate.SharedKeys.v44479, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove196), (EN.Certificate.SharedKeys.v44534, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (EN.Certificate.SharedKeys.v44489, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove209), (EN.Certificate.SharedKeys.v44544, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove177), (EN.Certificate.SharedKeys.v44686, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove198), (EN.Certificate.SharedKeys.v44732, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44489, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove210), (EN.Certificate.SharedKeys.v44544, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove181), (EN.Certificate.SharedKeys.v44686, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove200), (EN.Certificate.SharedKeys.v44732, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (EN.Certificate.SharedKeys.v44695, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove211), (EN.Certificate.SharedKeys.v44741, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove185), (EN.Certificate.SharedKeys.v44769, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove202), (EN.Certificate.SharedKeys.v44787, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12250 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-678673) 67108864, #[(⟨6, 5887, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39919, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12252, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove222), (EN.Certificate.SharedKeys.v23192, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove223), (EN.Certificate.SharedKeys.v23462, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove159), (EN.Certificate.SharedKeys.v30832, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove189), (EN.Certificate.SharedKeys.v31252, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove160), (EN.Certificate.SharedKeys.v30841, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove205), (EN.Certificate.SharedKeys.v31262, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove161), (EN.Certificate.SharedKeys.v37983, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove190), (EN.Certificate.SharedKeys.v38110, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove162), (EN.Certificate.SharedKeys.v30844, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove224), (EN.Certificate.SharedKeys.v31265, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove167), (EN.Certificate.SharedKeys.v37984, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove193), (EN.Certificate.SharedKeys.v38111, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove168), (EN.Certificate.SharedKeys.v37992, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove207), (EN.Certificate.SharedKeys.v38118, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove169), (EN.Certificate.SharedKeys.v43706, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove194), (EN.Certificate.SharedKeys.v43723, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove170), (EN.Certificate.SharedKeys.v44096, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove213), (EN.Certificate.SharedKeys.v44128, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove175), (EN.Certificate.SharedKeys.v44480, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove197), (EN.Certificate.SharedKeys.v44535, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (EN.Certificate.SharedKeys.v44489, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove209), (EN.Certificate.SharedKeys.v44544, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove177), (EN.Certificate.SharedKeys.v44686, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove198), (EN.Certificate.SharedKeys.v44732, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44491, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove215), (EN.Certificate.SharedKeys.v44546, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove183), (EN.Certificate.SharedKeys.v44687, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove201), (EN.Certificate.SharedKeys.v44733, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (EN.Certificate.SharedKeys.v44695, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove211), (EN.Certificate.SharedKeys.v44741, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove185), (EN.Certificate.SharedKeys.v44769, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove202), (EN.Certificate.SharedKeys.v44787, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-678673) 67108864, #[(⟨6, 5887, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39919, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12250 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-90855) 8388608, #[(⟨6, 5887, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 375777, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375871, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375935, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12251, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (EN.Certificate.SharedKeys.v43653, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove212), (EN.Certificate.SharedKeys.v43806, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove171), (EN.Certificate.SharedKeys.v44085, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove195), (EN.Certificate.SharedKeys.v44119, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove172), (EN.Certificate.SharedKeys.v44094, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove226), (EN.Certificate.SharedKeys.v44126, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove173), (EN.Certificate.SharedKeys.v44479, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove196), (EN.Certificate.SharedKeys.v44534, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (EN.Certificate.SharedKeys.v44096, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove213), (EN.Certificate.SharedKeys.v44128, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove175), (EN.Certificate.SharedKeys.v44480, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove197), (EN.Certificate.SharedKeys.v44535, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (EN.Certificate.SharedKeys.v44489, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove209), (EN.Certificate.SharedKeys.v44544, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove177), (EN.Certificate.SharedKeys.v44686, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove198), (EN.Certificate.SharedKeys.v44732, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44096, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove214), (EN.Certificate.SharedKeys.v44128, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove179), (EN.Certificate.SharedKeys.v44480, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove199), (EN.Certificate.SharedKeys.v44535, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove180), (EN.Certificate.SharedKeys.v44489, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove210), (EN.Certificate.SharedKeys.v44544, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove181), (EN.Certificate.SharedKeys.v44686, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove200), (EN.Certificate.SharedKeys.v44732, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (EN.Certificate.SharedKeys.v44491, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove215), (EN.Certificate.SharedKeys.v44546, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove183), (EN.Certificate.SharedKeys.v44687, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove201), (EN.Certificate.SharedKeys.v44733, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (EN.Certificate.SharedKeys.v44695, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove211), (EN.Certificate.SharedKeys.v44741, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove185), (EN.Certificate.SharedKeys.v44769, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove202), (EN.Certificate.SharedKeys.v44787, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows14464
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14480

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03782 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1384539) 33554432, #[(⟨5, 1023, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 1023, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 5887, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 32767, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03784, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove125), (EN.Certificate.SharedKeys.v12261, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove227), (EN.Certificate.SharedKeys.v14446, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove144), (EN.Certificate.SharedKeys.v14446, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove130), (EN.Certificate.SharedKeys.v15726, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove131), (EN.Certificate.SharedKeys.v14418, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove152), (EN.Certificate.SharedKeys.v15727, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove228), (EN.Certificate.SharedKeys.v15727, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove229), (EN.Certificate.SharedKeys.v15904, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove133), (EN.Certificate.SharedKeys.v14465, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove230), (EN.Certificate.SharedKeys.v15765, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove148), (EN.Certificate.SharedKeys.v15765, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove138), (EN.Certificate.SharedKeys.v15909, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove139), (EN.Certificate.SharedKeys.v15737, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove154), (EN.Certificate.SharedKeys.v15910, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove231), (EN.Certificate.SharedKeys.v15910, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove232), (EN.Certificate.SharedKeys.v15938, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove141)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03782 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2925541) 67108864, #[(⟨5, 1023, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 1023, 0, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 5887, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8191, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 16383, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 16383, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 32767, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03785, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove125), (EN.Certificate.SharedKeys.v12260, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove233), (EN.Certificate.SharedKeys.v14445, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove143), (EN.Certificate.SharedKeys.v14445, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove128), (EN.Certificate.SharedKeys.v15725, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove129), (EN.Certificate.SharedKeys.v14418, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove152), (EN.Certificate.SharedKeys.v15727, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove228), (EN.Certificate.SharedKeys.v15727, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove229), (EN.Certificate.SharedKeys.v15904, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove133), (EN.Certificate.SharedKeys.v14463, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove234), (EN.Certificate.SharedKeys.v15763, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove147), (EN.Certificate.SharedKeys.v15763, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove136), (EN.Certificate.SharedKeys.v15907, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove137), (EN.Certificate.SharedKeys.v15737, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove154), (EN.Certificate.SharedKeys.v15910, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove231), (EN.Certificate.SharedKeys.v15910, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove232), (EN.Certificate.SharedKeys.v15938, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove141)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03782 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-130449) 8388608, #[(⟨5, 1023, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 1023, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 5887, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 16383, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 32767, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03786, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove235), (EN.Certificate.SharedKeys.v12259, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (EN.Certificate.SharedKeys.v14417, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove127), (EN.Certificate.SharedKeys.v14445, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove143), (EN.Certificate.SharedKeys.v15725, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove129), (EN.Certificate.SharedKeys.v14446, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove144), (EN.Certificate.SharedKeys.v15726, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove131), (EN.Certificate.SharedKeys.v15727, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove228), (EN.Certificate.SharedKeys.v15904, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove133), (EN.Certificate.SharedKeys.v14462, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove146), (EN.Certificate.SharedKeys.v15735, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove135), (EN.Certificate.SharedKeys.v15763, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove147), (EN.Certificate.SharedKeys.v15907, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove137), (EN.Certificate.SharedKeys.v15765, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove148), (EN.Certificate.SharedKeys.v15909, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove139), (EN.Certificate.SharedKeys.v15910, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove231), (EN.Certificate.SharedKeys.v15938, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove141)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-130449) 8388608, #[(⟨5, 1023, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 1023, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 5887, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 16383, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 32767, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03782 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-396631) 67108864, #[(⟨5, 1023, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 1023, 0, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5887, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8191, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 16383, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 32767, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03783, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove125), (EN.Certificate.SharedKeys.v12284, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove236), (EN.Certificate.SharedKeys.v14462, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove146), (EN.Certificate.SharedKeys.v14462, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove134), (EN.Certificate.SharedKeys.v15735, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove135), (EN.Certificate.SharedKeys.v14463, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove234), (EN.Certificate.SharedKeys.v15763, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove147), (EN.Certificate.SharedKeys.v15763, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove136), (EN.Certificate.SharedKeys.v15907, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove137), (EN.Certificate.SharedKeys.v14465, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove230), (EN.Certificate.SharedKeys.v15765, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove148), (EN.Certificate.SharedKeys.v15765, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove138), (EN.Certificate.SharedKeys.v15909, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove139), (EN.Certificate.SharedKeys.v15737, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove154), (EN.Certificate.SharedKeys.v15910, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove231), (EN.Certificate.SharedKeys.v15910, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove232), (EN.Certificate.SharedKeys.v15938, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove141)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12256 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2357) 67108864, #[(⟨6, 5887, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375871, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12261, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (EN.Certificate.SharedKeys.v21614, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove155), (EN.Certificate.SharedKeys.v23454, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove156), (EN.Certificate.SharedKeys.v23460, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove157), (EN.Certificate.SharedKeys.v31254, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove158), (EN.Certificate.SharedKeys.v23460, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove159), (EN.Certificate.SharedKeys.v31254, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove160), (EN.Certificate.SharedKeys.v31261, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove161), (EN.Certificate.SharedKeys.v38112, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove162), (EN.Certificate.SharedKeys.v23463, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove163), (EN.Certificate.SharedKeys.v31256, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove164), (EN.Certificate.SharedKeys.v31263, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove165), (EN.Certificate.SharedKeys.v38113, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove166), (EN.Certificate.SharedKeys.v31263, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove167), (EN.Certificate.SharedKeys.v38113, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove168), (EN.Certificate.SharedKeys.v38117, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove169), (EN.Certificate.SharedKeys.v43724, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove170), (EN.Certificate.SharedKeys.v43807, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove171), (EN.Certificate.SharedKeys.v44120, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove172), (EN.Certificate.SharedKeys.v44127, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove173), (EN.Certificate.SharedKeys.v44536, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (EN.Certificate.SharedKeys.v44127, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove175), (EN.Certificate.SharedKeys.v44536, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (EN.Certificate.SharedKeys.v44543, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove177), (EN.Certificate.SharedKeys.v44734, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44129, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove179), (EN.Certificate.SharedKeys.v44537, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove180), (EN.Certificate.SharedKeys.v44545, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove181), (EN.Certificate.SharedKeys.v44735, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (EN.Certificate.SharedKeys.v44545, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove183), (EN.Certificate.SharedKeys.v44735, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (EN.Certificate.SharedKeys.v44740, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove185), (EN.Certificate.SharedKeys.v44788, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12256 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-338591) 67108864, #[(⟨6, 5887, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375791, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376830, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12260, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (EN.Certificate.SharedKeys.v23185, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove187), (EN.Certificate.SharedKeys.v23454, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove156), (EN.Certificate.SharedKeys.v30834, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove188), (EN.Certificate.SharedKeys.v31254, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove158), (EN.Certificate.SharedKeys.v30834, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove189), (EN.Certificate.SharedKeys.v31254, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove160), (EN.Certificate.SharedKeys.v37986, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove190), (EN.Certificate.SharedKeys.v38112, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove162), (EN.Certificate.SharedKeys.v30836, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove191), (EN.Certificate.SharedKeys.v31256, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove164), (EN.Certificate.SharedKeys.v37987, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove192), (EN.Certificate.SharedKeys.v38113, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove166), (EN.Certificate.SharedKeys.v37987, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove193), (EN.Certificate.SharedKeys.v38113, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove168), (EN.Certificate.SharedKeys.v43708, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove194), (EN.Certificate.SharedKeys.v43724, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove170), (EN.Certificate.SharedKeys.v44088, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove195), (EN.Certificate.SharedKeys.v44120, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove172), (EN.Certificate.SharedKeys.v44481, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove196), (EN.Certificate.SharedKeys.v44536, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (EN.Certificate.SharedKeys.v44481, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove197), (EN.Certificate.SharedKeys.v44536, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (EN.Certificate.SharedKeys.v44688, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove198), (EN.Certificate.SharedKeys.v44734, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44482, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove199), (EN.Certificate.SharedKeys.v44537, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove180), (EN.Certificate.SharedKeys.v44689, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove200), (EN.Certificate.SharedKeys.v44735, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (EN.Certificate.SharedKeys.v44689, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove201), (EN.Certificate.SharedKeys.v44735, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (EN.Certificate.SharedKeys.v44770, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove202), (EN.Certificate.SharedKeys.v44788, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12256 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-25421) 33554432, #[(⟨6, 5887, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39919, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12259, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove237), (EN.Certificate.SharedKeys.v23190, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove204), (EN.Certificate.SharedKeys.v23460, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove157), (EN.Certificate.SharedKeys.v30834, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove188), (EN.Certificate.SharedKeys.v31254, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove158), (EN.Certificate.SharedKeys.v30840, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove205), (EN.Certificate.SharedKeys.v31261, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove161), (EN.Certificate.SharedKeys.v37986, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove190), (EN.Certificate.SharedKeys.v38112, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove162), (EN.Certificate.SharedKeys.v30842, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove206), (EN.Certificate.SharedKeys.v31263, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove165), (EN.Certificate.SharedKeys.v37987, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove192), (EN.Certificate.SharedKeys.v38113, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove166), (EN.Certificate.SharedKeys.v37991, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove207), (EN.Certificate.SharedKeys.v38117, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove169), (EN.Certificate.SharedKeys.v43708, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove194), (EN.Certificate.SharedKeys.v43724, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove170), (EN.Certificate.SharedKeys.v44095, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove238), (EN.Certificate.SharedKeys.v44127, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove173), (EN.Certificate.SharedKeys.v44481, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove196), (EN.Certificate.SharedKeys.v44536, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (EN.Certificate.SharedKeys.v44488, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove209), (EN.Certificate.SharedKeys.v44543, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove177), (EN.Certificate.SharedKeys.v44688, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove198), (EN.Certificate.SharedKeys.v44734, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44490, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove210), (EN.Certificate.SharedKeys.v44545, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove181), (EN.Certificate.SharedKeys.v44689, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove200), (EN.Certificate.SharedKeys.v44735, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (EN.Certificate.SharedKeys.v44694, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove211), (EN.Certificate.SharedKeys.v44740, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove185), (EN.Certificate.SharedKeys.v44770, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove202), (EN.Certificate.SharedKeys.v44788, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-25421) 33554432, #[(⟨6, 5887, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39919, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12256 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-856113) 67108864, #[(⟨6, 5887, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39919, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12258, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (EN.Certificate.SharedKeys.v23193, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove239), (EN.Certificate.SharedKeys.v23463, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove163), (EN.Certificate.SharedKeys.v30836, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove191), (EN.Certificate.SharedKeys.v31256, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove164), (EN.Certificate.SharedKeys.v30842, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove206), (EN.Certificate.SharedKeys.v31263, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove165), (EN.Certificate.SharedKeys.v37987, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove192), (EN.Certificate.SharedKeys.v38113, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove166), (EN.Certificate.SharedKeys.v30842, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove224), (EN.Certificate.SharedKeys.v31263, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove167), (EN.Certificate.SharedKeys.v37987, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove193), (EN.Certificate.SharedKeys.v38113, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove168), (EN.Certificate.SharedKeys.v37991, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove207), (EN.Certificate.SharedKeys.v38117, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove169), (EN.Certificate.SharedKeys.v43708, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove194), (EN.Certificate.SharedKeys.v43724, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove170), (EN.Certificate.SharedKeys.v44097, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove214), (EN.Certificate.SharedKeys.v44129, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove179), (EN.Certificate.SharedKeys.v44482, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove199), (EN.Certificate.SharedKeys.v44537, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove180), (EN.Certificate.SharedKeys.v44490, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove210), (EN.Certificate.SharedKeys.v44545, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove181), (EN.Certificate.SharedKeys.v44689, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove200), (EN.Certificate.SharedKeys.v44735, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (EN.Certificate.SharedKeys.v44490, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove215), (EN.Certificate.SharedKeys.v44545, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove183), (EN.Certificate.SharedKeys.v44689, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove201), (EN.Certificate.SharedKeys.v44735, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (EN.Certificate.SharedKeys.v44694, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove211), (EN.Certificate.SharedKeys.v44740, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove185), (EN.Certificate.SharedKeys.v44770, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove202), (EN.Certificate.SharedKeys.v44788, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12256 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (59879) 8388608, #[(⟨6, 5887, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 375777, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375871, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375935, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12257, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (EN.Certificate.SharedKeys.v43654, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove212), (EN.Certificate.SharedKeys.v43807, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove171), (EN.Certificate.SharedKeys.v44088, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove195), (EN.Certificate.SharedKeys.v44120, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove172), (EN.Certificate.SharedKeys.v44095, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove238), (EN.Certificate.SharedKeys.v44127, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove173), (EN.Certificate.SharedKeys.v44481, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove196), (EN.Certificate.SharedKeys.v44536, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (EN.Certificate.SharedKeys.v44095, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove240), (EN.Certificate.SharedKeys.v44127, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove175), (EN.Certificate.SharedKeys.v44481, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove197), (EN.Certificate.SharedKeys.v44536, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (EN.Certificate.SharedKeys.v44488, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove209), (EN.Certificate.SharedKeys.v44543, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove177), (EN.Certificate.SharedKeys.v44688, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove198), (EN.Certificate.SharedKeys.v44734, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44097, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove214), (EN.Certificate.SharedKeys.v44129, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove179), (EN.Certificate.SharedKeys.v44482, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove199), (EN.Certificate.SharedKeys.v44537, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove180), (EN.Certificate.SharedKeys.v44490, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove210), (EN.Certificate.SharedKeys.v44545, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove181), (EN.Certificate.SharedKeys.v44689, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove200), (EN.Certificate.SharedKeys.v44735, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (EN.Certificate.SharedKeys.v44490, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove215), (EN.Certificate.SharedKeys.v44545, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove183), (EN.Certificate.SharedKeys.v44689, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove201), (EN.Certificate.SharedKeys.v44735, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (EN.Certificate.SharedKeys.v44694, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove211), (EN.Certificate.SharedKeys.v44740, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove185), (EN.Certificate.SharedKeys.v44770, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove202), (EN.Certificate.SharedKeys.v44788, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12262 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (19295) 1048576, #[(⟨6, 5887, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48127, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 113663, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 375807, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 376063, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 376319, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 376831, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12265, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (EN.Certificate.SharedKeys.v21615, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove155), (EN.Certificate.SharedKeys.v23469, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove156), (EN.Certificate.SharedKeys.v23469, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove157), (EN.Certificate.SharedKeys.v31272, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove158), (EN.Certificate.SharedKeys.v23469, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove159), (EN.Certificate.SharedKeys.v31272, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove160), (EN.Certificate.SharedKeys.v31272, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove161), (EN.Certificate.SharedKeys.v38120, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove162), (EN.Certificate.SharedKeys.v23469, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove163), (EN.Certificate.SharedKeys.v31272, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove164), (EN.Certificate.SharedKeys.v31272, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove165), (EN.Certificate.SharedKeys.v38120, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove166), (EN.Certificate.SharedKeys.v31272, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove167), (EN.Certificate.SharedKeys.v38120, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove168), (EN.Certificate.SharedKeys.v38120, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove169), (EN.Certificate.SharedKeys.v43725, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove170), (EN.Certificate.SharedKeys.v43798, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove171), (EN.Certificate.SharedKeys.v44130, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove172), (EN.Certificate.SharedKeys.v44130, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove173), (EN.Certificate.SharedKeys.v44547, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (EN.Certificate.SharedKeys.v44130, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove175), (EN.Certificate.SharedKeys.v44547, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (EN.Certificate.SharedKeys.v44547, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove177), (EN.Certificate.SharedKeys.v44742, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44130, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove179), (EN.Certificate.SharedKeys.v44547, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove180), (EN.Certificate.SharedKeys.v44547, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove181), (EN.Certificate.SharedKeys.v44742, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (EN.Certificate.SharedKeys.v44547, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove183), (EN.Certificate.SharedKeys.v44742, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (EN.Certificate.SharedKeys.v44742, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove185), (EN.Certificate.SharedKeys.v44789, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12262 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-378869) 67108864, #[(⟨6, 5887, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39919, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48127, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113647, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113663, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375791, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376063, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376318, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376319, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376830, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12264, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove241), (EN.Certificate.SharedKeys.v23194, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove187), (EN.Certificate.SharedKeys.v23469, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove156), (EN.Certificate.SharedKeys.v30845, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove188), (EN.Certificate.SharedKeys.v31272, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove158), (EN.Certificate.SharedKeys.v30845, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove189), (EN.Certificate.SharedKeys.v31272, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove160), (EN.Certificate.SharedKeys.v37994, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove190), (EN.Certificate.SharedKeys.v38120, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove162), (EN.Certificate.SharedKeys.v30845, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove191), (EN.Certificate.SharedKeys.v31272, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove164), (EN.Certificate.SharedKeys.v37994, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove192), (EN.Certificate.SharedKeys.v38120, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove166), (EN.Certificate.SharedKeys.v37994, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove193), (EN.Certificate.SharedKeys.v38120, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove168), (EN.Certificate.SharedKeys.v43710, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove194), (EN.Certificate.SharedKeys.v43725, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove170), (EN.Certificate.SharedKeys.v44098, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove221), (EN.Certificate.SharedKeys.v44130, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove172), (EN.Certificate.SharedKeys.v44492, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove196), (EN.Certificate.SharedKeys.v44547, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (EN.Certificate.SharedKeys.v44492, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove197), (EN.Certificate.SharedKeys.v44547, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (EN.Certificate.SharedKeys.v44696, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove198), (EN.Certificate.SharedKeys.v44742, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44492, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove199), (EN.Certificate.SharedKeys.v44547, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove180), (EN.Certificate.SharedKeys.v44696, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove200), (EN.Certificate.SharedKeys.v44742, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (EN.Certificate.SharedKeys.v44696, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove201), (EN.Certificate.SharedKeys.v44742, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (EN.Certificate.SharedKeys.v44771, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove202), (EN.Certificate.SharedKeys.v44789, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-378869) 67108864, #[(⟨6, 5887, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39919, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48127, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113647, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113663, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375791, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376063, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376318, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376319, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376830, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def row14 : WeightedRow := ⟨mkRat (-378869) 67108864, #[(⟨6, 5887, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39919, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48127, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113647, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113663, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375791, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376063, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376318, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376319, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376830, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def row15 : WeightedRow := ⟨mkRat (-378869) 67108864, #[(⟨6, 5887, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39919, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48127, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113647, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113663, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375791, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376063, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376318, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376319, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376830, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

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

end EN.Certificate.ReplayDegreeRows.Rows14480
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14496

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12262 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2124241) 67108864, #[(⟨6, 5887, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 375777, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 375935, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 376062, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 376063, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 376318, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 376319, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 376830, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12263, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (EN.Certificate.SharedKeys.v43644, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove212), (EN.Certificate.SharedKeys.v43798, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove171), (EN.Certificate.SharedKeys.v44098, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove221), (EN.Certificate.SharedKeys.v44130, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove172), (EN.Certificate.SharedKeys.v44098, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove208), (EN.Certificate.SharedKeys.v44130, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove173), (EN.Certificate.SharedKeys.v44492, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove196), (EN.Certificate.SharedKeys.v44547, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (EN.Certificate.SharedKeys.v44098, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove213), (EN.Certificate.SharedKeys.v44130, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove175), (EN.Certificate.SharedKeys.v44492, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove197), (EN.Certificate.SharedKeys.v44547, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (EN.Certificate.SharedKeys.v44492, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove209), (EN.Certificate.SharedKeys.v44547, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove177), (EN.Certificate.SharedKeys.v44696, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove198), (EN.Certificate.SharedKeys.v44742, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44098, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove214), (EN.Certificate.SharedKeys.v44130, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove179), (EN.Certificate.SharedKeys.v44492, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove199), (EN.Certificate.SharedKeys.v44547, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove180), (EN.Certificate.SharedKeys.v44492, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove210), (EN.Certificate.SharedKeys.v44547, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove181), (EN.Certificate.SharedKeys.v44696, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove200), (EN.Certificate.SharedKeys.v44742, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (EN.Certificate.SharedKeys.v44492, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove215), (EN.Certificate.SharedKeys.v44547, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove183), (EN.Certificate.SharedKeys.v44696, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove201), (EN.Certificate.SharedKeys.v44742, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (EN.Certificate.SharedKeys.v44696, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove211), (EN.Certificate.SharedKeys.v44742, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove185), (EN.Certificate.SharedKeys.v44771, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove202), (EN.Certificate.SharedKeys.v44789, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12266 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-484733) 67108864, #[(⟨6, 5887, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 113663, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375807, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375871, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 376319, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376831, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12270, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (EN.Certificate.SharedKeys.v21617, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove155), (EN.Certificate.SharedKeys.v23470, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove156), (EN.Certificate.SharedKeys.v23470, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove157), (EN.Certificate.SharedKeys.v31273, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove158), (EN.Certificate.SharedKeys.v23472, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove159), (EN.Certificate.SharedKeys.v31274, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove160), (EN.Certificate.SharedKeys.v31274, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove161), (EN.Certificate.SharedKeys.v38121, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove162), (EN.Certificate.SharedKeys.v23472, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove163), (EN.Certificate.SharedKeys.v31274, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove164), (EN.Certificate.SharedKeys.v31274, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove165), (EN.Certificate.SharedKeys.v38121, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove166), (EN.Certificate.SharedKeys.v31276, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove167), (EN.Certificate.SharedKeys.v38122, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove168), (EN.Certificate.SharedKeys.v38122, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove169), (EN.Certificate.SharedKeys.v43726, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove170), (EN.Certificate.SharedKeys.v43802, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove171), (EN.Certificate.SharedKeys.v44133, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove172), (EN.Certificate.SharedKeys.v44133, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove173), (EN.Certificate.SharedKeys.v44550, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (EN.Certificate.SharedKeys.v44134, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove175), (EN.Certificate.SharedKeys.v44551, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (EN.Certificate.SharedKeys.v44551, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove177), (EN.Certificate.SharedKeys.v44745, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44134, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove179), (EN.Certificate.SharedKeys.v44551, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove180), (EN.Certificate.SharedKeys.v44551, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove181), (EN.Certificate.SharedKeys.v44745, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (EN.Certificate.SharedKeys.v44552, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove183), (EN.Certificate.SharedKeys.v44746, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (EN.Certificate.SharedKeys.v44746, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove185), (EN.Certificate.SharedKeys.v44791, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12266 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-111717) 33554432, #[(⟨6, 5887, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39919, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12269, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove220), (EN.Certificate.SharedKeys.v23191, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove225), (EN.Certificate.SharedKeys.v23470, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove156), (EN.Certificate.SharedKeys.v30846, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove188), (EN.Certificate.SharedKeys.v31273, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove158), (EN.Certificate.SharedKeys.v30847, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove189), (EN.Certificate.SharedKeys.v31274, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove160), (EN.Certificate.SharedKeys.v37995, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove190), (EN.Certificate.SharedKeys.v38121, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove162), (EN.Certificate.SharedKeys.v30847, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove191), (EN.Certificate.SharedKeys.v31274, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove164), (EN.Certificate.SharedKeys.v37995, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove192), (EN.Certificate.SharedKeys.v38121, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove166), (EN.Certificate.SharedKeys.v37996, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove193), (EN.Certificate.SharedKeys.v38122, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove168), (EN.Certificate.SharedKeys.v43711, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove194), (EN.Certificate.SharedKeys.v43726, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove170), (EN.Certificate.SharedKeys.v44092, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove195), (EN.Certificate.SharedKeys.v44133, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove172), (EN.Certificate.SharedKeys.v44495, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove196), (EN.Certificate.SharedKeys.v44550, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (EN.Certificate.SharedKeys.v44496, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove197), (EN.Certificate.SharedKeys.v44551, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (EN.Certificate.SharedKeys.v44699, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove198), (EN.Certificate.SharedKeys.v44745, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44496, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove199), (EN.Certificate.SharedKeys.v44551, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove180), (EN.Certificate.SharedKeys.v44699, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove200), (EN.Certificate.SharedKeys.v44745, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (EN.Certificate.SharedKeys.v44700, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove201), (EN.Certificate.SharedKeys.v44746, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (EN.Certificate.SharedKeys.v44773, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove202), (EN.Certificate.SharedKeys.v44791, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-111717) 33554432, #[(⟨6, 5887, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39919, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12266 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (118377) 33554432, #[(⟨6, 5887, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39919, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375791, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376830, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12268, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove222), (EN.Certificate.SharedKeys.v23196, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove223), (EN.Certificate.SharedKeys.v23472, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove159), (EN.Certificate.SharedKeys.v30847, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove189), (EN.Certificate.SharedKeys.v31274, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove160), (EN.Certificate.SharedKeys.v30847, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove205), (EN.Certificate.SharedKeys.v31274, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove161), (EN.Certificate.SharedKeys.v37995, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove190), (EN.Certificate.SharedKeys.v38121, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove162), (EN.Certificate.SharedKeys.v30849, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove224), (EN.Certificate.SharedKeys.v31276, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove167), (EN.Certificate.SharedKeys.v37996, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove193), (EN.Certificate.SharedKeys.v38122, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove168), (EN.Certificate.SharedKeys.v37996, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove207), (EN.Certificate.SharedKeys.v38122, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove169), (EN.Certificate.SharedKeys.v43711, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove194), (EN.Certificate.SharedKeys.v43726, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove170), (EN.Certificate.SharedKeys.v44101, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove213), (EN.Certificate.SharedKeys.v44134, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove175), (EN.Certificate.SharedKeys.v44496, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove197), (EN.Certificate.SharedKeys.v44551, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (EN.Certificate.SharedKeys.v44496, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove209), (EN.Certificate.SharedKeys.v44551, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove177), (EN.Certificate.SharedKeys.v44699, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove198), (EN.Certificate.SharedKeys.v44745, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44497, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove215), (EN.Certificate.SharedKeys.v44552, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove183), (EN.Certificate.SharedKeys.v44700, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove201), (EN.Certificate.SharedKeys.v44746, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (EN.Certificate.SharedKeys.v44700, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove211), (EN.Certificate.SharedKeys.v44746, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove185), (EN.Certificate.SharedKeys.v44773, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove202), (EN.Certificate.SharedKeys.v44791, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (118377) 33554432, #[(⟨6, 5887, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39919, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375791, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376830, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12266 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (99365) 16777216, #[(⟨6, 5887, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 375777, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375871, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375935, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375935, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 376063, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 376318, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376830, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12267, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (EN.Certificate.SharedKeys.v43647, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove212), (EN.Certificate.SharedKeys.v43802, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove171), (EN.Certificate.SharedKeys.v44092, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove195), (EN.Certificate.SharedKeys.v44133, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove172), (EN.Certificate.SharedKeys.v44092, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove226), (EN.Certificate.SharedKeys.v44133, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove173), (EN.Certificate.SharedKeys.v44495, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove196), (EN.Certificate.SharedKeys.v44550, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (EN.Certificate.SharedKeys.v44101, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove213), (EN.Certificate.SharedKeys.v44134, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove175), (EN.Certificate.SharedKeys.v44496, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove197), (EN.Certificate.SharedKeys.v44551, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (EN.Certificate.SharedKeys.v44496, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove209), (EN.Certificate.SharedKeys.v44551, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove177), (EN.Certificate.SharedKeys.v44699, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove198), (EN.Certificate.SharedKeys.v44745, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44101, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove214), (EN.Certificate.SharedKeys.v44134, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove179), (EN.Certificate.SharedKeys.v44496, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove199), (EN.Certificate.SharedKeys.v44551, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove180), (EN.Certificate.SharedKeys.v44496, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove210), (EN.Certificate.SharedKeys.v44551, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove181), (EN.Certificate.SharedKeys.v44699, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove200), (EN.Certificate.SharedKeys.v44745, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (EN.Certificate.SharedKeys.v44497, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove215), (EN.Certificate.SharedKeys.v44552, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove183), (EN.Certificate.SharedKeys.v44700, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove201), (EN.Certificate.SharedKeys.v44746, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (EN.Certificate.SharedKeys.v44700, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove211), (EN.Certificate.SharedKeys.v44746, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove185), (EN.Certificate.SharedKeys.v44773, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove202), (EN.Certificate.SharedKeys.v44791, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03760 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-7654715) 67108864, #[(⟨5, 1023, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 1023, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5887, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -4), (⟨6, 16383, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8191, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 32767, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03761, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove125), (EN.Certificate.SharedKeys.v12275, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove236), (EN.Certificate.SharedKeys.v14423, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove146), (EN.Certificate.SharedKeys.v14423, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove134), (EN.Certificate.SharedKeys.v15702, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove135), (EN.Certificate.SharedKeys.v14485, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove153), (EN.Certificate.SharedKeys.v15742, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove147), (EN.Certificate.SharedKeys.v15742, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove136), (EN.Certificate.SharedKeys.v15889, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove137), (EN.Certificate.SharedKeys.v14485, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove219), (EN.Certificate.SharedKeys.v15742, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove148), (EN.Certificate.SharedKeys.v15742, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove138), (EN.Certificate.SharedKeys.v15889, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove139), (EN.Certificate.SharedKeys.v15797, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove154), (EN.Certificate.SharedKeys.v15914, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove149), (EN.Certificate.SharedKeys.v15914, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove140), (EN.Certificate.SharedKeys.v15930, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove242)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03760 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1159419) 67108864, #[(⟨5, 1023, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 1023, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 5887, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8191, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 16383, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 32767, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03764, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove235), (EN.Certificate.SharedKeys.v12237, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (EN.Certificate.SharedKeys.v14401, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove127), (EN.Certificate.SharedKeys.v14421, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove143), (EN.Certificate.SharedKeys.v15701, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove129), (EN.Certificate.SharedKeys.v14421, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove144), (EN.Certificate.SharedKeys.v15701, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove131), (EN.Certificate.SharedKeys.v15740, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove145), (EN.Certificate.SharedKeys.v15888, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove243), (EN.Certificate.SharedKeys.v14423, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove146), (EN.Certificate.SharedKeys.v15702, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove135), (EN.Certificate.SharedKeys.v15742, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove147), (EN.Certificate.SharedKeys.v15889, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove137), (EN.Certificate.SharedKeys.v15742, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove148), (EN.Certificate.SharedKeys.v15889, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove139), (EN.Certificate.SharedKeys.v15914, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove149), (EN.Certificate.SharedKeys.v15930, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove242)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1159419) 67108864, #[(⟨5, 1023, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 1023, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 5887, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8191, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 16383, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 32767, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03760 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-916055) 67108864, #[(⟨5, 1023, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 1023, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5887, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8191, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 16383, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 32767, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03762, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove244), (EN.Certificate.SharedKeys.v12273, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove151), (EN.Certificate.SharedKeys.v14421, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove143), (EN.Certificate.SharedKeys.v14421, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove128), (EN.Certificate.SharedKeys.v15701, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove129), (EN.Certificate.SharedKeys.v14483, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove152), (EN.Certificate.SharedKeys.v15740, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove145), (EN.Certificate.SharedKeys.v15740, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove132), (EN.Certificate.SharedKeys.v15888, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove243), (EN.Certificate.SharedKeys.v14485, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove153), (EN.Certificate.SharedKeys.v15742, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove147), (EN.Certificate.SharedKeys.v15742, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove136), (EN.Certificate.SharedKeys.v15889, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove137), (EN.Certificate.SharedKeys.v15797, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove154), (EN.Certificate.SharedKeys.v15914, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove149), (EN.Certificate.SharedKeys.v15914, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove140), (EN.Certificate.SharedKeys.v15930, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove242)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-916055) 67108864, #[(⟨5, 1023, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 1023, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5887, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8191, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 16383, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 32767, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12271 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1468431) 16777216, #[(⟨6, 5887, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 113663, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375807, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375871, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 376319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376831, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12275, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (EN.Certificate.SharedKeys.v21618, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove155), (EN.Certificate.SharedKeys.v23473, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove156), (EN.Certificate.SharedKeys.v23473, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove157), (EN.Certificate.SharedKeys.v31277, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove158), (EN.Certificate.SharedKeys.v23480, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove159), (EN.Certificate.SharedKeys.v31281, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove160), (EN.Certificate.SharedKeys.v31281, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove161), (EN.Certificate.SharedKeys.v38123, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove162), (EN.Certificate.SharedKeys.v23480, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove163), (EN.Certificate.SharedKeys.v31281, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove164), (EN.Certificate.SharedKeys.v31281, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove165), (EN.Certificate.SharedKeys.v38123, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove166), (EN.Certificate.SharedKeys.v31291, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove167), (EN.Certificate.SharedKeys.v38127, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove168), (EN.Certificate.SharedKeys.v38127, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove169), (EN.Certificate.SharedKeys.v43727, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove170), (EN.Certificate.SharedKeys.v43810, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove171), (EN.Certificate.SharedKeys.v44142, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove172), (EN.Certificate.SharedKeys.v44142, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove173), (EN.Certificate.SharedKeys.v44564, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (EN.Certificate.SharedKeys.v44146, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove175), (EN.Certificate.SharedKeys.v44567, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (EN.Certificate.SharedKeys.v44567, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove177), (EN.Certificate.SharedKeys.v44757, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44146, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove179), (EN.Certificate.SharedKeys.v44567, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove180), (EN.Certificate.SharedKeys.v44567, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove181), (EN.Certificate.SharedKeys.v44757, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (EN.Certificate.SharedKeys.v44572, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove183), (EN.Certificate.SharedKeys.v44761, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (EN.Certificate.SharedKeys.v44761, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove185), (EN.Certificate.SharedKeys.v44792, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12271 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (748105) 67108864, #[(⟨6, 5887, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39919, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12274, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove220), (EN.Certificate.SharedKeys.v23186, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove225), (EN.Certificate.SharedKeys.v23473, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove156), (EN.Certificate.SharedKeys.v30850, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove188), (EN.Certificate.SharedKeys.v31277, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove158), (EN.Certificate.SharedKeys.v30854, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove189), (EN.Certificate.SharedKeys.v31281, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove160), (EN.Certificate.SharedKeys.v37998, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove190), (EN.Certificate.SharedKeys.v38123, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove162), (EN.Certificate.SharedKeys.v30854, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove191), (EN.Certificate.SharedKeys.v31281, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove164), (EN.Certificate.SharedKeys.v37998, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove192), (EN.Certificate.SharedKeys.v38123, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove166), (EN.Certificate.SharedKeys.v38004, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove193), (EN.Certificate.SharedKeys.v38127, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove168), (EN.Certificate.SharedKeys.v43713, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove194), (EN.Certificate.SharedKeys.v43727, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove170), (EN.Certificate.SharedKeys.v44089, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove195), (EN.Certificate.SharedKeys.v44142, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove172), (EN.Certificate.SharedKeys.v44509, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove196), (EN.Certificate.SharedKeys.v44564, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (EN.Certificate.SharedKeys.v44512, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove197), (EN.Certificate.SharedKeys.v44567, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (EN.Certificate.SharedKeys.v44711, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove198), (EN.Certificate.SharedKeys.v44757, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44512, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove199), (EN.Certificate.SharedKeys.v44567, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove180), (EN.Certificate.SharedKeys.v44711, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove200), (EN.Certificate.SharedKeys.v44757, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (EN.Certificate.SharedKeys.v44715, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove201), (EN.Certificate.SharedKeys.v44761, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (EN.Certificate.SharedKeys.v44774, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove202), (EN.Certificate.SharedKeys.v44792, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (748105) 67108864, #[(⟨6, 5887, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39919, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12271 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (504179) 67108864, #[(⟨6, 5887, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39919, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375791, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376830, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12273, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove222), (EN.Certificate.SharedKeys.v23197, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove223), (EN.Certificate.SharedKeys.v23480, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove159), (EN.Certificate.SharedKeys.v30854, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove189), (EN.Certificate.SharedKeys.v31281, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove160), (EN.Certificate.SharedKeys.v30854, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove205), (EN.Certificate.SharedKeys.v31281, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove161), (EN.Certificate.SharedKeys.v37998, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove190), (EN.Certificate.SharedKeys.v38123, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove162), (EN.Certificate.SharedKeys.v30864, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove224), (EN.Certificate.SharedKeys.v31291, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove167), (EN.Certificate.SharedKeys.v38004, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove193), (EN.Certificate.SharedKeys.v38127, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove168), (EN.Certificate.SharedKeys.v38004, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove207), (EN.Certificate.SharedKeys.v38127, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove169), (EN.Certificate.SharedKeys.v43713, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove194), (EN.Certificate.SharedKeys.v43727, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove170), (EN.Certificate.SharedKeys.v44104, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove245), (EN.Certificate.SharedKeys.v44146, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove175), (EN.Certificate.SharedKeys.v44512, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove197), (EN.Certificate.SharedKeys.v44567, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (EN.Certificate.SharedKeys.v44512, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove209), (EN.Certificate.SharedKeys.v44567, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove177), (EN.Certificate.SharedKeys.v44711, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove198), (EN.Certificate.SharedKeys.v44757, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44517, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove215), (EN.Certificate.SharedKeys.v44572, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove183), (EN.Certificate.SharedKeys.v44715, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove201), (EN.Certificate.SharedKeys.v44761, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (EN.Certificate.SharedKeys.v44715, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove211), (EN.Certificate.SharedKeys.v44761, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove185), (EN.Certificate.SharedKeys.v44774, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove202), (EN.Certificate.SharedKeys.v44792, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14496
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14512

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12271 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (504179) 67108864, #[(⟨6, 5887, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39919, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375791, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376830, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12273, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove222), (EN.Certificate.SharedKeys.v23197, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove223), (EN.Certificate.SharedKeys.v23480, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove159), (EN.Certificate.SharedKeys.v30854, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove189), (EN.Certificate.SharedKeys.v31281, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove160), (EN.Certificate.SharedKeys.v30854, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove205), (EN.Certificate.SharedKeys.v31281, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove161), (EN.Certificate.SharedKeys.v37998, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove190), (EN.Certificate.SharedKeys.v38123, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove162), (EN.Certificate.SharedKeys.v30864, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove224), (EN.Certificate.SharedKeys.v31291, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove167), (EN.Certificate.SharedKeys.v38004, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove193), (EN.Certificate.SharedKeys.v38127, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove168), (EN.Certificate.SharedKeys.v38004, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove207), (EN.Certificate.SharedKeys.v38127, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove169), (EN.Certificate.SharedKeys.v43713, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove194), (EN.Certificate.SharedKeys.v43727, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove170), (EN.Certificate.SharedKeys.v44104, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove245), (EN.Certificate.SharedKeys.v44146, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove175), (EN.Certificate.SharedKeys.v44512, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove197), (EN.Certificate.SharedKeys.v44567, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (EN.Certificate.SharedKeys.v44512, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove209), (EN.Certificate.SharedKeys.v44567, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove177), (EN.Certificate.SharedKeys.v44711, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove198), (EN.Certificate.SharedKeys.v44757, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44517, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove215), (EN.Certificate.SharedKeys.v44572, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove183), (EN.Certificate.SharedKeys.v44715, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove201), (EN.Certificate.SharedKeys.v44761, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (EN.Certificate.SharedKeys.v44715, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove211), (EN.Certificate.SharedKeys.v44761, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove185), (EN.Certificate.SharedKeys.v44774, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove202), (EN.Certificate.SharedKeys.v44792, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12271 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-94011) 33554432, #[(⟨6, 5887, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 375777, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375871, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375935, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 376063, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 376318, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376830, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12272, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (EN.Certificate.SharedKeys.v43655, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove212), (EN.Certificate.SharedKeys.v43810, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove171), (EN.Certificate.SharedKeys.v44089, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove195), (EN.Certificate.SharedKeys.v44142, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove172), (EN.Certificate.SharedKeys.v44089, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove226), (EN.Certificate.SharedKeys.v44142, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove173), (EN.Certificate.SharedKeys.v44509, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove196), (EN.Certificate.SharedKeys.v44564, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (EN.Certificate.SharedKeys.v44104, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove245), (EN.Certificate.SharedKeys.v44146, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove175), (EN.Certificate.SharedKeys.v44512, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove197), (EN.Certificate.SharedKeys.v44567, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (EN.Certificate.SharedKeys.v44512, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove209), (EN.Certificate.SharedKeys.v44567, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove177), (EN.Certificate.SharedKeys.v44711, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove198), (EN.Certificate.SharedKeys.v44757, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44104, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove246), (EN.Certificate.SharedKeys.v44146, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove179), (EN.Certificate.SharedKeys.v44512, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove199), (EN.Certificate.SharedKeys.v44567, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove180), (EN.Certificate.SharedKeys.v44512, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove210), (EN.Certificate.SharedKeys.v44567, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove181), (EN.Certificate.SharedKeys.v44711, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove200), (EN.Certificate.SharedKeys.v44757, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (EN.Certificate.SharedKeys.v44517, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove215), (EN.Certificate.SharedKeys.v44572, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove183), (EN.Certificate.SharedKeys.v44715, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove201), (EN.Certificate.SharedKeys.v44761, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (EN.Certificate.SharedKeys.v44715, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove211), (EN.Certificate.SharedKeys.v44761, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove185), (EN.Certificate.SharedKeys.v44774, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove202), (EN.Certificate.SharedKeys.v44792, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03768 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-823893) 67108864, #[(⟨5, 1023, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 1023, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5887, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 16383, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03769, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove125), (EN.Certificate.SharedKeys.v12281, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove236), (EN.Certificate.SharedKeys.v14429, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove146), (EN.Certificate.SharedKeys.v14458, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove134), (EN.Certificate.SharedKeys.v15713, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove135), (EN.Certificate.SharedKeys.v14458, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove153), (EN.Certificate.SharedKeys.v15713, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove147), (EN.Certificate.SharedKeys.v15759, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove136), (EN.Certificate.SharedKeys.v15893, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove137), (EN.Certificate.SharedKeys.v14490, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove219), (EN.Certificate.SharedKeys.v15747, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove148), (EN.Certificate.SharedKeys.v15777, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove138), (EN.Certificate.SharedKeys.v15899, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove139), (EN.Certificate.SharedKeys.v15777, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove154), (EN.Certificate.SharedKeys.v15899, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove149), (EN.Certificate.SharedKeys.v15923, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove140), (EN.Certificate.SharedKeys.v15933, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove242)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03768 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-115887) 16777216, #[(⟨5, 1023, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 1023, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8191, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 16383, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 16383, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03776, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove125), (EN.Certificate.SharedKeys.v12242, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (EN.Certificate.SharedKeys.v14405, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove127), (EN.Certificate.SharedKeys.v14405, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove143), (EN.Certificate.SharedKeys.v15706, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove129), (EN.Certificate.SharedKeys.v14427, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove144), (EN.Certificate.SharedKeys.v15711, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove131), (EN.Certificate.SharedKeys.v15711, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove145), (EN.Certificate.SharedKeys.v15892, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove243), (EN.Certificate.SharedKeys.v14429, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove146), (EN.Certificate.SharedKeys.v15713, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove135), (EN.Certificate.SharedKeys.v15713, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove147), (EN.Certificate.SharedKeys.v15893, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove137), (EN.Certificate.SharedKeys.v15747, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove148), (EN.Certificate.SharedKeys.v15899, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove139), (EN.Certificate.SharedKeys.v15899, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove149), (EN.Certificate.SharedKeys.v15933, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove242)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03768 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-54471) 8388608, #[(⟨5, 1023, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 1023, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 5887, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 16383, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03772, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove216), (EN.Certificate.SharedKeys.v12252, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove126), (EN.Certificate.SharedKeys.v14405, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove127), (EN.Certificate.SharedKeys.v14439, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove128), (EN.Certificate.SharedKeys.v15706, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove129), (EN.Certificate.SharedKeys.v14455, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove130), (EN.Certificate.SharedKeys.v15711, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove131), (EN.Certificate.SharedKeys.v15757, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove132), (EN.Certificate.SharedKeys.v15892, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove243), (EN.Certificate.SharedKeys.v14458, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove134), (EN.Certificate.SharedKeys.v15713, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove135), (EN.Certificate.SharedKeys.v15759, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove136), (EN.Certificate.SharedKeys.v15893, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove137), (EN.Certificate.SharedKeys.v15777, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove138), (EN.Certificate.SharedKeys.v15899, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove139), (EN.Certificate.SharedKeys.v15923, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove140), (EN.Certificate.SharedKeys.v15933, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove242)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-54471) 8388608, #[(⟨5, 1023, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 1023, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 5887, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 16383, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03768 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1498619) 67108864, #[(⟨5, 1023, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 1023, 0, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5887, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8191, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 16383, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 16383, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03770, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove125), (EN.Certificate.SharedKeys.v12278, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove218), (EN.Certificate.SharedKeys.v14427, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove144), (EN.Certificate.SharedKeys.v14455, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove130), (EN.Certificate.SharedKeys.v15711, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove131), (EN.Certificate.SharedKeys.v14455, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove152), (EN.Certificate.SharedKeys.v15711, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove145), (EN.Certificate.SharedKeys.v15757, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove132), (EN.Certificate.SharedKeys.v15892, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove243), (EN.Certificate.SharedKeys.v14490, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove219), (EN.Certificate.SharedKeys.v15747, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove148), (EN.Certificate.SharedKeys.v15777, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove138), (EN.Certificate.SharedKeys.v15899, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove139), (EN.Certificate.SharedKeys.v15777, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove154), (EN.Certificate.SharedKeys.v15899, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove149), (EN.Certificate.SharedKeys.v15923, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove140), (EN.Certificate.SharedKeys.v15933, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove242)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12276 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1363881) 67108864, #[(⟨6, 5887, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375871, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12281, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (EN.Certificate.SharedKeys.v21619, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove155), (EN.Certificate.SharedKeys.v23474, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove156), (EN.Certificate.SharedKeys.v23476, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove157), (EN.Certificate.SharedKeys.v31278, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove158), (EN.Certificate.SharedKeys.v23476, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove159), (EN.Certificate.SharedKeys.v31278, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove160), (EN.Certificate.SharedKeys.v31284, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove161), (EN.Certificate.SharedKeys.v38124, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove162), (EN.Certificate.SharedKeys.v23481, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove163), (EN.Certificate.SharedKeys.v31282, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove164), (EN.Certificate.SharedKeys.v31287, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove165), (EN.Certificate.SharedKeys.v38125, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove166), (EN.Certificate.SharedKeys.v31287, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove167), (EN.Certificate.SharedKeys.v38125, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove168), (EN.Certificate.SharedKeys.v38129, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove169), (EN.Certificate.SharedKeys.v43728, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove170), (EN.Certificate.SharedKeys.v43811, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove171), (EN.Certificate.SharedKeys.v44143, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove172), (EN.Certificate.SharedKeys.v44144, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove173), (EN.Certificate.SharedKeys.v44565, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (EN.Certificate.SharedKeys.v44144, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove175), (EN.Certificate.SharedKeys.v44565, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (EN.Certificate.SharedKeys.v44569, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove177), (EN.Certificate.SharedKeys.v44758, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44147, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove179), (EN.Certificate.SharedKeys.v44568, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove180), (EN.Certificate.SharedKeys.v44571, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove181), (EN.Certificate.SharedKeys.v44759, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (EN.Certificate.SharedKeys.v44571, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove183), (EN.Certificate.SharedKeys.v44759, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (EN.Certificate.SharedKeys.v44762, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove185), (EN.Certificate.SharedKeys.v44793, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12276 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1011757) 67108864, #[(⟨6, 5887, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375791, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376830, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12280, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (EN.Certificate.SharedKeys.v23187, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove225), (EN.Certificate.SharedKeys.v23474, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove156), (EN.Certificate.SharedKeys.v30851, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove188), (EN.Certificate.SharedKeys.v31278, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove158), (EN.Certificate.SharedKeys.v30851, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove189), (EN.Certificate.SharedKeys.v31278, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove160), (EN.Certificate.SharedKeys.v37999, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove190), (EN.Certificate.SharedKeys.v38124, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove162), (EN.Certificate.SharedKeys.v30855, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove191), (EN.Certificate.SharedKeys.v31282, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove164), (EN.Certificate.SharedKeys.v38000, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove192), (EN.Certificate.SharedKeys.v38125, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove166), (EN.Certificate.SharedKeys.v38000, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove193), (EN.Certificate.SharedKeys.v38125, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove168), (EN.Certificate.SharedKeys.v43714, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove194), (EN.Certificate.SharedKeys.v43728, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove170), (EN.Certificate.SharedKeys.v44090, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove195), (EN.Certificate.SharedKeys.v44143, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove172), (EN.Certificate.SharedKeys.v44510, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove196), (EN.Certificate.SharedKeys.v44565, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (EN.Certificate.SharedKeys.v44510, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove197), (EN.Certificate.SharedKeys.v44565, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (EN.Certificate.SharedKeys.v44712, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove198), (EN.Certificate.SharedKeys.v44758, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44513, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove199), (EN.Certificate.SharedKeys.v44568, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove180), (EN.Certificate.SharedKeys.v44713, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove200), (EN.Certificate.SharedKeys.v44759, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (EN.Certificate.SharedKeys.v44713, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove201), (EN.Certificate.SharedKeys.v44759, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (EN.Certificate.SharedKeys.v44775, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove202), (EN.Certificate.SharedKeys.v44793, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12276 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-515597) 67108864, #[(⟨6, 5887, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39919, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12279, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove237), (EN.Certificate.SharedKeys.v23192, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove247), (EN.Certificate.SharedKeys.v23476, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove157), (EN.Certificate.SharedKeys.v30851, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove188), (EN.Certificate.SharedKeys.v31278, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove158), (EN.Certificate.SharedKeys.v30857, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove205), (EN.Certificate.SharedKeys.v31284, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove161), (EN.Certificate.SharedKeys.v37999, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove190), (EN.Certificate.SharedKeys.v38124, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove162), (EN.Certificate.SharedKeys.v30860, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove206), (EN.Certificate.SharedKeys.v31287, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove165), (EN.Certificate.SharedKeys.v38000, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove192), (EN.Certificate.SharedKeys.v38125, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove166), (EN.Certificate.SharedKeys.v38006, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove207), (EN.Certificate.SharedKeys.v38129, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove169), (EN.Certificate.SharedKeys.v43714, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove194), (EN.Certificate.SharedKeys.v43728, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove170), (EN.Certificate.SharedKeys.v44096, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove226), (EN.Certificate.SharedKeys.v44144, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove173), (EN.Certificate.SharedKeys.v44510, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove196), (EN.Certificate.SharedKeys.v44565, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (EN.Certificate.SharedKeys.v44514, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove209), (EN.Certificate.SharedKeys.v44569, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove177), (EN.Certificate.SharedKeys.v44712, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove198), (EN.Certificate.SharedKeys.v44758, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44516, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove210), (EN.Certificate.SharedKeys.v44571, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove181), (EN.Certificate.SharedKeys.v44713, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove200), (EN.Certificate.SharedKeys.v44759, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (EN.Certificate.SharedKeys.v44716, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove211), (EN.Certificate.SharedKeys.v44762, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove185), (EN.Certificate.SharedKeys.v44775, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove202), (EN.Certificate.SharedKeys.v44793, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-515597) 67108864, #[(⟨6, 5887, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39919, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12276 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-780205) 33554432, #[(⟨6, 5887, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39919, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12278, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (EN.Certificate.SharedKeys.v23198, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove239), (EN.Certificate.SharedKeys.v23481, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove163), (EN.Certificate.SharedKeys.v30855, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove191), (EN.Certificate.SharedKeys.v31282, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove164), (EN.Certificate.SharedKeys.v30860, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove206), (EN.Certificate.SharedKeys.v31287, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove165), (EN.Certificate.SharedKeys.v38000, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove192), (EN.Certificate.SharedKeys.v38125, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove166), (EN.Certificate.SharedKeys.v30860, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove224), (EN.Certificate.SharedKeys.v31287, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove167), (EN.Certificate.SharedKeys.v38000, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove193), (EN.Certificate.SharedKeys.v38125, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove168), (EN.Certificate.SharedKeys.v38006, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove207), (EN.Certificate.SharedKeys.v38129, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove169), (EN.Certificate.SharedKeys.v43714, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove194), (EN.Certificate.SharedKeys.v43728, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove170), (EN.Certificate.SharedKeys.v44105, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove246), (EN.Certificate.SharedKeys.v44147, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove179), (EN.Certificate.SharedKeys.v44513, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove199), (EN.Certificate.SharedKeys.v44568, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove180), (EN.Certificate.SharedKeys.v44516, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove210), (EN.Certificate.SharedKeys.v44571, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove181), (EN.Certificate.SharedKeys.v44713, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove200), (EN.Certificate.SharedKeys.v44759, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (EN.Certificate.SharedKeys.v44516, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove215), (EN.Certificate.SharedKeys.v44571, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove183), (EN.Certificate.SharedKeys.v44713, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove201), (EN.Certificate.SharedKeys.v44759, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (EN.Certificate.SharedKeys.v44716, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove211), (EN.Certificate.SharedKeys.v44762, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove185), (EN.Certificate.SharedKeys.v44775, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove202), (EN.Certificate.SharedKeys.v44793, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12276 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1570705) 67108864, #[(⟨6, 5887, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 375777, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375871, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375935, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12277, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (EN.Certificate.SharedKeys.v43656, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove212), (EN.Certificate.SharedKeys.v43811, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove171), (EN.Certificate.SharedKeys.v44090, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove195), (EN.Certificate.SharedKeys.v44143, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove172), (EN.Certificate.SharedKeys.v44096, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove226), (EN.Certificate.SharedKeys.v44144, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove173), (EN.Certificate.SharedKeys.v44510, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove196), (EN.Certificate.SharedKeys.v44565, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (EN.Certificate.SharedKeys.v44096, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove245), (EN.Certificate.SharedKeys.v44144, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove175), (EN.Certificate.SharedKeys.v44510, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove197), (EN.Certificate.SharedKeys.v44565, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (EN.Certificate.SharedKeys.v44514, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove209), (EN.Certificate.SharedKeys.v44569, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove177), (EN.Certificate.SharedKeys.v44712, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove198), (EN.Certificate.SharedKeys.v44758, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44105, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove246), (EN.Certificate.SharedKeys.v44147, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove179), (EN.Certificate.SharedKeys.v44513, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove199), (EN.Certificate.SharedKeys.v44568, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove180), (EN.Certificate.SharedKeys.v44516, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove210), (EN.Certificate.SharedKeys.v44571, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove181), (EN.Certificate.SharedKeys.v44713, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove200), (EN.Certificate.SharedKeys.v44759, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (EN.Certificate.SharedKeys.v44516, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove215), (EN.Certificate.SharedKeys.v44571, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove183), (EN.Certificate.SharedKeys.v44713, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove201), (EN.Certificate.SharedKeys.v44759, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (EN.Certificate.SharedKeys.v44716, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove211), (EN.Certificate.SharedKeys.v44762, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove185), (EN.Certificate.SharedKeys.v44775, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove202), (EN.Certificate.SharedKeys.v44793, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03780 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-576335) 67108864, #[(⟨5, 1023, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 1023, 0, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5887, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -4), (⟨6, 8191, 0, 12, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -4), (⟨6, 16383, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -4), (⟨6, 32767, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03781, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove125), (EN.Certificate.SharedKeys.v12285, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove236), (EN.Certificate.SharedKeys.v14464, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove146), (EN.Certificate.SharedKeys.v14464, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove134), (EN.Certificate.SharedKeys.v15736, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove135), (EN.Certificate.SharedKeys.v14464, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove234), (EN.Certificate.SharedKeys.v15764, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove147), (EN.Certificate.SharedKeys.v15764, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove136), (EN.Certificate.SharedKeys.v15908, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove137), (EN.Certificate.SharedKeys.v14464, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove230), (EN.Certificate.SharedKeys.v15764, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove148), (EN.Certificate.SharedKeys.v15764, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove138), (EN.Certificate.SharedKeys.v15908, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove139), (EN.Certificate.SharedKeys.v15736, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove154), (EN.Certificate.SharedKeys.v15908, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove248), (EN.Certificate.SharedKeys.v15908, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove249), (EN.Certificate.SharedKeys.v15937, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove242)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03780 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-154749) 33554432, #[(⟨5, 1023, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 1023, 0, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5887, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 0, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8191, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -3), (⟨6, 16383, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -3), (⟨6, 16383, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 32767, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03783, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove250), (EN.Certificate.SharedKeys.v12258, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (EN.Certificate.SharedKeys.v14416, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove127), (EN.Certificate.SharedKeys.v14444, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove143), (EN.Certificate.SharedKeys.v15724, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove129), (EN.Certificate.SharedKeys.v14444, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove144), (EN.Certificate.SharedKeys.v15724, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove131), (EN.Certificate.SharedKeys.v15724, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove251), (EN.Certificate.SharedKeys.v15903, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove243), (EN.Certificate.SharedKeys.v14464, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove146), (EN.Certificate.SharedKeys.v15736, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove135), (EN.Certificate.SharedKeys.v15764, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove147), (EN.Certificate.SharedKeys.v15908, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove137), (EN.Certificate.SharedKeys.v15764, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove148), (EN.Certificate.SharedKeys.v15908, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove139), (EN.Certificate.SharedKeys.v15908, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove248), (EN.Certificate.SharedKeys.v15937, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove242)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-154749) 33554432, #[(⟨5, 1023, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 1023, 0, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5887, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 0, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8191, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -3), (⟨6, 16383, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -3), (⟨6, 16383, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 32767, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows14512
end
