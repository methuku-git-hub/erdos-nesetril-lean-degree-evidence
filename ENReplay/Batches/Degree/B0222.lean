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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows14208
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P007
public import ENReplay.Keys.P014
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P020
public import ENReplay.Keys.P022
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P043
public import ENReplay.Keys.P047
public import ENReplay.Keys.P051
public import ENReplay.Keys.P053
public import ENReplay.Keys.P058
public import ENReplay.Keys.P062
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
public import ENReplay.Keys.P071
public import ENReplay.Keys.P072

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows14208

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03324 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-440951) 33554432, #[(⟨5, 255, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 0, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5875, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6655, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -4), (⟨6, 7167, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8157, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03325, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove0), (EN.Certificate.SharedKeys.v12100, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove1), (EN.Certificate.SharedKeys.v13231, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove2), (EN.Certificate.SharedKeys.v13231, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove3), (EN.Certificate.SharedKeys.v14550, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove4), (EN.Certificate.SharedKeys.v13924, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove5), (EN.Certificate.SharedKeys.v14943, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove6), (EN.Certificate.SharedKeys.v14943, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove7), (EN.Certificate.SharedKeys.v15284, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove8), (EN.Certificate.SharedKeys.v13924, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove9), (EN.Certificate.SharedKeys.v14943, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove10), (EN.Certificate.SharedKeys.v14943, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove11), (EN.Certificate.SharedKeys.v15284, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove12), (EN.Certificate.SharedKeys.v15452, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove13), (EN.Certificate.SharedKeys.v15560, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove14), (EN.Certificate.SharedKeys.v15560, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove15), (EN.Certificate.SharedKeys.v15734, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03324 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-653737) 67108864, #[(⟨5, 255, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 0, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 767, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7103, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2047, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7167, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6015, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03331, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove17), (EN.Certificate.SharedKeys.v06851, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove18), (EN.Certificate.SharedKeys.v08154, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove19), (EN.Certificate.SharedKeys.v10781, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove20), (EN.Certificate.SharedKeys.v11631, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove21), (EN.Certificate.SharedKeys.v10781, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove22), (EN.Certificate.SharedKeys.v11631, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove23), (EN.Certificate.SharedKeys.v14090, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove24), (EN.Certificate.SharedKeys.v14415, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove25), (EN.Certificate.SharedKeys.v13231, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove2), (EN.Certificate.SharedKeys.v14550, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove4), (EN.Certificate.SharedKeys.v14943, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove6), (EN.Certificate.SharedKeys.v15284, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove8), (EN.Certificate.SharedKeys.v14943, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove10), (EN.Certificate.SharedKeys.v15284, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove12), (EN.Certificate.SharedKeys.v15560, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove14), (EN.Certificate.SharedKeys.v15734, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-653737) 67108864, #[(⟨5, 255, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 0, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 767, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7103, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2047, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7167, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6015, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03324 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (27713) 67108864, #[(⟨5, 255, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 0, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1783, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7103, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2047, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8159, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03327, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove26), (EN.Certificate.SharedKeys.v08984, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove27), (EN.Certificate.SharedKeys.v10781, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove20), (EN.Certificate.SharedKeys.v10781, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove28), (EN.Certificate.SharedKeys.v11631, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove21), (EN.Certificate.SharedKeys.v13408, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove29), (EN.Certificate.SharedKeys.v14090, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove24), (EN.Certificate.SharedKeys.v14090, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove30), (EN.Certificate.SharedKeys.v14415, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove25), (EN.Certificate.SharedKeys.v13924, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove5), (EN.Certificate.SharedKeys.v14943, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove6), (EN.Certificate.SharedKeys.v14943, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove7), (EN.Certificate.SharedKeys.v15284, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove8), (EN.Certificate.SharedKeys.v15452, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove13), (EN.Certificate.SharedKeys.v15560, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove14), (EN.Certificate.SharedKeys.v15560, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove15), (EN.Certificate.SharedKeys.v15734, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (27713) 67108864, #[(⟨5, 255, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 0, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1783, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7103, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2047, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8159, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12096 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-372223) 67108864, #[(⟨6, 5875, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48115, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 113643, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375783, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376039, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 376047, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376057, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12100, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove31), (EN.Certificate.SharedKeys.v21586, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove32), (EN.Certificate.SharedKeys.v23314, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove33), (EN.Certificate.SharedKeys.v23314, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove34), (EN.Certificate.SharedKeys.v30963, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove35), (EN.Certificate.SharedKeys.v23361, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove36), (EN.Certificate.SharedKeys.v31071, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove37), (EN.Certificate.SharedKeys.v31071, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove38), (EN.Certificate.SharedKeys.v37957, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove39), (EN.Certificate.SharedKeys.v23361, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove40), (EN.Certificate.SharedKeys.v31071, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove41), (EN.Certificate.SharedKeys.v31071, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove42), (EN.Certificate.SharedKeys.v37957, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove43), (EN.Certificate.SharedKeys.v31173, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove44), (EN.Certificate.SharedKeys.v38056, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove45), (EN.Certificate.SharedKeys.v38056, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove46), (EN.Certificate.SharedKeys.v43696, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove47), (EN.Certificate.SharedKeys.v43769, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove48), (EN.Certificate.SharedKeys.v43911, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove49), (EN.Certificate.SharedKeys.v43911, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove50), (EN.Certificate.SharedKeys.v44171, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove51), (EN.Certificate.SharedKeys.v43966, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove52), (EN.Certificate.SharedKeys.v44221, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove53), (EN.Certificate.SharedKeys.v44221, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove54), (EN.Certificate.SharedKeys.v44284, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (EN.Certificate.SharedKeys.v43966, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove56), (EN.Certificate.SharedKeys.v44221, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove57), (EN.Certificate.SharedKeys.v44221, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove58), (EN.Certificate.SharedKeys.v44284, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove59), (EN.Certificate.SharedKeys.v44335, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove60), (EN.Certificate.SharedKeys.v44462, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (EN.Certificate.SharedKeys.v44462, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove62), (EN.Certificate.SharedKeys.v44566, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12096 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-145561) 67108864, #[(⟨6, 5875, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39535, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376058, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12099, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove64), (EN.Certificate.SharedKeys.v22003, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove65), (EN.Certificate.SharedKeys.v23314, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove33), (EN.Certificate.SharedKeys.v25338, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove66), (EN.Certificate.SharedKeys.v30963, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove35), (EN.Certificate.SharedKeys.v28215, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove67), (EN.Certificate.SharedKeys.v31071, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove37), (EN.Certificate.SharedKeys.v35167, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove68), (EN.Certificate.SharedKeys.v37957, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove39), (EN.Certificate.SharedKeys.v28215, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove69), (EN.Certificate.SharedKeys.v31071, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove41), (EN.Certificate.SharedKeys.v35167, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove70), (EN.Certificate.SharedKeys.v37957, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove43), (EN.Certificate.SharedKeys.v37908, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove71), (EN.Certificate.SharedKeys.v38056, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove45), (EN.Certificate.SharedKeys.v43671, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove72), (EN.Certificate.SharedKeys.v43696, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove47), (EN.Certificate.SharedKeys.v32426, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove73), (EN.Certificate.SharedKeys.v43911, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove49), (EN.Certificate.SharedKeys.v35478, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove74), (EN.Certificate.SharedKeys.v44171, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove51), (EN.Certificate.SharedKeys.v40920, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove75), (EN.Certificate.SharedKeys.v44221, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove53), (EN.Certificate.SharedKeys.v41497, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove76), (EN.Certificate.SharedKeys.v44284, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (EN.Certificate.SharedKeys.v40920, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove77), (EN.Certificate.SharedKeys.v44221, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove57), (EN.Certificate.SharedKeys.v41497, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove78), (EN.Certificate.SharedKeys.v44284, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove59), (EN.Certificate.SharedKeys.v44390, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove79), (EN.Certificate.SharedKeys.v44462, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (EN.Certificate.SharedKeys.v44511, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove80), (EN.Certificate.SharedKeys.v44566, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-145561) 67108864, #[(⟨6, 5875, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39535, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376058, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12096 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-998513) 67108864, #[(⟨6, 5875, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113657, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375779, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12098, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove81), (EN.Certificate.SharedKeys.v22592, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove82), (EN.Certificate.SharedKeys.v23361, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove36), (EN.Certificate.SharedKeys.v28215, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove67), (EN.Certificate.SharedKeys.v31071, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove37), (EN.Certificate.SharedKeys.v28215, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove83), (EN.Certificate.SharedKeys.v31071, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove38), (EN.Certificate.SharedKeys.v35167, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove68), (EN.Certificate.SharedKeys.v37957, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove39), (EN.Certificate.SharedKeys.v30764, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove84), (EN.Certificate.SharedKeys.v31173, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove44), (EN.Certificate.SharedKeys.v37908, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove71), (EN.Certificate.SharedKeys.v38056, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove45), (EN.Certificate.SharedKeys.v37908, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove85), (EN.Certificate.SharedKeys.v38056, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove46), (EN.Certificate.SharedKeys.v43671, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove72), (EN.Certificate.SharedKeys.v43696, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove47), (EN.Certificate.SharedKeys.v38368, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove86), (EN.Certificate.SharedKeys.v43966, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove52), (EN.Certificate.SharedKeys.v40920, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove75), (EN.Certificate.SharedKeys.v44221, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove53), (EN.Certificate.SharedKeys.v40920, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove87), (EN.Certificate.SharedKeys.v44221, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove54), (EN.Certificate.SharedKeys.v41497, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove76), (EN.Certificate.SharedKeys.v44284, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (EN.Certificate.SharedKeys.v44310, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove88), (EN.Certificate.SharedKeys.v44335, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove60), (EN.Certificate.SharedKeys.v44390, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove79), (EN.Certificate.SharedKeys.v44462, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (EN.Certificate.SharedKeys.v44390, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove89), (EN.Certificate.SharedKeys.v44462, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove62), (EN.Certificate.SharedKeys.v44511, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove80), (EN.Certificate.SharedKeys.v44566, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-998513) 67108864, #[(⟨6, 5875, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113657, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375779, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12096 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-395463) 67108864, #[(⟨6, 5875, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48112, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59325, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120443, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 376043, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120699, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376056, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12097, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove31), (EN.Certificate.SharedKeys.v30879, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove90), (EN.Certificate.SharedKeys.v43769, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove48), (EN.Certificate.SharedKeys.v32426, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove73), (EN.Certificate.SharedKeys.v43911, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove49), (EN.Certificate.SharedKeys.v32426, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove91), (EN.Certificate.SharedKeys.v43911, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove50), (EN.Certificate.SharedKeys.v35478, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove74), (EN.Certificate.SharedKeys.v44171, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove51), (EN.Certificate.SharedKeys.v38368, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove86), (EN.Certificate.SharedKeys.v43966, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove52), (EN.Certificate.SharedKeys.v40920, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove75), (EN.Certificate.SharedKeys.v44221, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove53), (EN.Certificate.SharedKeys.v40920, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove87), (EN.Certificate.SharedKeys.v44221, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove54), (EN.Certificate.SharedKeys.v41497, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove76), (EN.Certificate.SharedKeys.v44284, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (EN.Certificate.SharedKeys.v38368, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove92), (EN.Certificate.SharedKeys.v43966, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove56), (EN.Certificate.SharedKeys.v40920, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove77), (EN.Certificate.SharedKeys.v44221, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove57), (EN.Certificate.SharedKeys.v40920, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove93), (EN.Certificate.SharedKeys.v44221, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove58), (EN.Certificate.SharedKeys.v41497, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove78), (EN.Certificate.SharedKeys.v44284, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove59), (EN.Certificate.SharedKeys.v44310, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove88), (EN.Certificate.SharedKeys.v44335, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove60), (EN.Certificate.SharedKeys.v44390, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove79), (EN.Certificate.SharedKeys.v44462, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (EN.Certificate.SharedKeys.v44390, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove89), (EN.Certificate.SharedKeys.v44462, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove62), (EN.Certificate.SharedKeys.v44511, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove80), (EN.Certificate.SharedKeys.v44566, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03336 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1512655) 67108864, #[(⟨5, 255, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5875, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03337, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove0), (EN.Certificate.SharedKeys.v12107, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove1), (EN.Certificate.SharedKeys.v13238, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove2), (EN.Certificate.SharedKeys.v13368, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove3), (EN.Certificate.SharedKeys.v14554, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove4), (EN.Certificate.SharedKeys.v13831, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove5), (EN.Certificate.SharedKeys.v14883, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove94), (EN.Certificate.SharedKeys.v15047, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove7), (EN.Certificate.SharedKeys.v15290, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove8), (EN.Certificate.SharedKeys.v14043, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove9), (EN.Certificate.SharedKeys.v15018, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove10), (EN.Certificate.SharedKeys.v15104, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove11), (EN.Certificate.SharedKeys.v15360, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove95), (EN.Certificate.SharedKeys.v15455, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove13), (EN.Certificate.SharedKeys.v15566, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove14), (EN.Certificate.SharedKeys.v15633, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove15), (EN.Certificate.SharedKeys.v15739, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03336 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-413781) 67108864, #[(⟨5, 255, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03351, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove0), (EN.Certificate.SharedKeys.v06857, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove18), (EN.Certificate.SharedKeys.v08158, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove19), (EN.Certificate.SharedKeys.v10728, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove96), (EN.Certificate.SharedKeys.v11637, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove21), (EN.Certificate.SharedKeys.v10795, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove22), (EN.Certificate.SharedKeys.v11681, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove23), (EN.Certificate.SharedKeys.v14103, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove24), (EN.Certificate.SharedKeys.v14420, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove25), (EN.Certificate.SharedKeys.v13238, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove2), (EN.Certificate.SharedKeys.v14554, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove4), (EN.Certificate.SharedKeys.v14883, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove94), (EN.Certificate.SharedKeys.v15290, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove8), (EN.Certificate.SharedKeys.v15018, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove10), (EN.Certificate.SharedKeys.v15360, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove95), (EN.Certificate.SharedKeys.v15566, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove14), (EN.Certificate.SharedKeys.v15739, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03336 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-461335) 33554432, #[(⟨5, 255, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 767, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03346, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove0), (EN.Certificate.SharedKeys.v06968, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove97), (EN.Certificate.SharedKeys.v08158, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove19), (EN.Certificate.SharedKeys.v10873, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove28), (EN.Certificate.SharedKeys.v11637, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove21), (EN.Certificate.SharedKeys.v10892, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove98), (EN.Certificate.SharedKeys.v11681, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove23), (EN.Certificate.SharedKeys.v14242, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove30), (EN.Certificate.SharedKeys.v14420, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove25), (EN.Certificate.SharedKeys.v13368, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove3), (EN.Certificate.SharedKeys.v14554, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove4), (EN.Certificate.SharedKeys.v15047, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove7), (EN.Certificate.SharedKeys.v15290, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove8), (EN.Certificate.SharedKeys.v15104, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove11), (EN.Certificate.SharedKeys.v15360, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove95), (EN.Certificate.SharedKeys.v15633, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove15), (EN.Certificate.SharedKeys.v15739, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03336 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-554203) 33554432, #[(⟨5, 255, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03342, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove0), (EN.Certificate.SharedKeys.v08910, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove27), (EN.Certificate.SharedKeys.v10728, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove96), (EN.Certificate.SharedKeys.v10873, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove28), (EN.Certificate.SharedKeys.v11637, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove21), (EN.Certificate.SharedKeys.v13417, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove29), (EN.Certificate.SharedKeys.v14103, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove24), (EN.Certificate.SharedKeys.v14242, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove30), (EN.Certificate.SharedKeys.v14420, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove25), (EN.Certificate.SharedKeys.v13831, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove5), (EN.Certificate.SharedKeys.v14883, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove94), (EN.Certificate.SharedKeys.v15047, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove7), (EN.Certificate.SharedKeys.v15290, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove8), (EN.Certificate.SharedKeys.v15455, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove13), (EN.Certificate.SharedKeys.v15566, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove14), (EN.Certificate.SharedKeys.v15633, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove15), (EN.Certificate.SharedKeys.v15739, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03336 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2279) 524288, #[(⟨5, 255, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03339, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove0), (EN.Certificate.SharedKeys.v09050, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove99), (EN.Certificate.SharedKeys.v10795, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove22), (EN.Certificate.SharedKeys.v10892, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove98), (EN.Certificate.SharedKeys.v11681, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove23), (EN.Certificate.SharedKeys.v13417, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove29), (EN.Certificate.SharedKeys.v14103, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove24), (EN.Certificate.SharedKeys.v14242, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove30), (EN.Certificate.SharedKeys.v14420, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove25), (EN.Certificate.SharedKeys.v14043, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove9), (EN.Certificate.SharedKeys.v15018, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove10), (EN.Certificate.SharedKeys.v15104, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove11), (EN.Certificate.SharedKeys.v15360, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove95), (EN.Certificate.SharedKeys.v15455, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove13), (EN.Certificate.SharedKeys.v15566, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove14), (EN.Certificate.SharedKeys.v15633, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove15), (EN.Certificate.SharedKeys.v15739, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14208
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14224

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12101 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1924063) 67108864, #[(⟨6, 5875, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12107, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove31), (EN.Certificate.SharedKeys.v21587, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove32), (EN.Certificate.SharedKeys.v23315, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove33), (EN.Certificate.SharedKeys.v23324, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove34), (EN.Certificate.SharedKeys.v30964, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove35), (EN.Certificate.SharedKeys.v23352, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove36), (EN.Certificate.SharedKeys.v31059, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove37), (EN.Certificate.SharedKeys.v31085, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove38), (EN.Certificate.SharedKeys.v37958, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove39), (EN.Certificate.SharedKeys.v23368, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove40), (EN.Certificate.SharedKeys.v31074, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove41), (EN.Certificate.SharedKeys.v31094, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove42), (EN.Certificate.SharedKeys.v37972, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove43), (EN.Certificate.SharedKeys.v31174, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove44), (EN.Certificate.SharedKeys.v38048, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove45), (EN.Certificate.SharedKeys.v38061, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove46), (EN.Certificate.SharedKeys.v43697, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove47), (EN.Certificate.SharedKeys.v43770, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove48), (EN.Certificate.SharedKeys.v43912, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove49), (EN.Certificate.SharedKeys.v43917, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove50), (EN.Certificate.SharedKeys.v44172, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove51), (EN.Certificate.SharedKeys.v43959, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove52), (EN.Certificate.SharedKeys.v44216, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove100), (EN.Certificate.SharedKeys.v44225, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove101), (EN.Certificate.SharedKeys.v44285, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (EN.Certificate.SharedKeys.v43970, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove56), (EN.Certificate.SharedKeys.v44222, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove102), (EN.Certificate.SharedKeys.v44227, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove58), (EN.Certificate.SharedKeys.v44290, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove59), (EN.Certificate.SharedKeys.v44336, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove60), (EN.Certificate.SharedKeys.v44463, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (EN.Certificate.SharedKeys.v44468, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove62), (EN.Certificate.SharedKeys.v44567, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12101 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-767167) 67108864, #[(⟨6, 5875, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12106, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove31), (EN.Certificate.SharedKeys.v22004, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove65), (EN.Certificate.SharedKeys.v23315, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove33), (EN.Certificate.SharedKeys.v25347, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove66), (EN.Certificate.SharedKeys.v30964, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove35), (EN.Certificate.SharedKeys.v28190, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove67), (EN.Certificate.SharedKeys.v31059, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove37), (EN.Certificate.SharedKeys.v35169, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove68), (EN.Certificate.SharedKeys.v37958, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove39), (EN.Certificate.SharedKeys.v28220, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove69), (EN.Certificate.SharedKeys.v31074, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove41), (EN.Certificate.SharedKeys.v35183, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove70), (EN.Certificate.SharedKeys.v37972, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove43), (EN.Certificate.SharedKeys.v37897, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove71), (EN.Certificate.SharedKeys.v38048, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove45), (EN.Certificate.SharedKeys.v43672, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove72), (EN.Certificate.SharedKeys.v43697, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove47), (EN.Certificate.SharedKeys.v32427, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove73), (EN.Certificate.SharedKeys.v43912, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove49), (EN.Certificate.SharedKeys.v35479, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove74), (EN.Certificate.SharedKeys.v44172, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove51), (EN.Certificate.SharedKeys.v40911, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove103), (EN.Certificate.SharedKeys.v44216, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove100), (EN.Certificate.SharedKeys.v41500, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove76), (EN.Certificate.SharedKeys.v44285, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (EN.Certificate.SharedKeys.v40933, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove77), (EN.Certificate.SharedKeys.v44222, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove102), (EN.Certificate.SharedKeys.v41530, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove78), (EN.Certificate.SharedKeys.v44290, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove59), (EN.Certificate.SharedKeys.v44391, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove79), (EN.Certificate.SharedKeys.v44463, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (EN.Certificate.SharedKeys.v44512, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove80), (EN.Certificate.SharedKeys.v44567, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12101 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (22289) 67108864, #[(⟨6, 5875, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39535, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12105, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove31), (EN.Certificate.SharedKeys.v22024, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove104), (EN.Certificate.SharedKeys.v23324, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove34), (EN.Certificate.SharedKeys.v25347, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove66), (EN.Certificate.SharedKeys.v30964, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove35), (EN.Certificate.SharedKeys.v28235, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove83), (EN.Certificate.SharedKeys.v31085, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove38), (EN.Certificate.SharedKeys.v35169, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove68), (EN.Certificate.SharedKeys.v37958, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove39), (EN.Certificate.SharedKeys.v28255, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove105), (EN.Certificate.SharedKeys.v31094, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove42), (EN.Certificate.SharedKeys.v35183, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove70), (EN.Certificate.SharedKeys.v37972, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove43), (EN.Certificate.SharedKeys.v37918, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove85), (EN.Certificate.SharedKeys.v38061, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove46), (EN.Certificate.SharedKeys.v43672, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove72), (EN.Certificate.SharedKeys.v43697, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove47), (EN.Certificate.SharedKeys.v32459, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove91), (EN.Certificate.SharedKeys.v43917, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove50), (EN.Certificate.SharedKeys.v35479, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove74), (EN.Certificate.SharedKeys.v44172, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove51), (EN.Certificate.SharedKeys.v40938, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove87), (EN.Certificate.SharedKeys.v44225, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove101), (EN.Certificate.SharedKeys.v41500, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove76), (EN.Certificate.SharedKeys.v44285, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (EN.Certificate.SharedKeys.v40948, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove93), (EN.Certificate.SharedKeys.v44227, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove58), (EN.Certificate.SharedKeys.v41530, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove78), (EN.Certificate.SharedKeys.v44290, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove59), (EN.Certificate.SharedKeys.v44396, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove89), (EN.Certificate.SharedKeys.v44468, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove62), (EN.Certificate.SharedKeys.v44512, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove80), (EN.Certificate.SharedKeys.v44567, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12101 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-260343) 33554432, #[(⟨6, 5875, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39662, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12104, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove31), (EN.Certificate.SharedKeys.v22578, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove82), (EN.Certificate.SharedKeys.v23352, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove36), (EN.Certificate.SharedKeys.v28190, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove67), (EN.Certificate.SharedKeys.v31059, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove37), (EN.Certificate.SharedKeys.v28235, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove83), (EN.Certificate.SharedKeys.v31085, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove38), (EN.Certificate.SharedKeys.v35169, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove68), (EN.Certificate.SharedKeys.v37958, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove39), (EN.Certificate.SharedKeys.v30765, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove84), (EN.Certificate.SharedKeys.v31174, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove44), (EN.Certificate.SharedKeys.v37897, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove71), (EN.Certificate.SharedKeys.v38048, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove45), (EN.Certificate.SharedKeys.v37918, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove85), (EN.Certificate.SharedKeys.v38061, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove46), (EN.Certificate.SharedKeys.v43672, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove72), (EN.Certificate.SharedKeys.v43697, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove47), (EN.Certificate.SharedKeys.v38353, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove86), (EN.Certificate.SharedKeys.v43959, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove52), (EN.Certificate.SharedKeys.v40911, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove103), (EN.Certificate.SharedKeys.v44216, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove100), (EN.Certificate.SharedKeys.v40938, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove87), (EN.Certificate.SharedKeys.v44225, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove101), (EN.Certificate.SharedKeys.v41500, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove76), (EN.Certificate.SharedKeys.v44285, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (EN.Certificate.SharedKeys.v44311, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove88), (EN.Certificate.SharedKeys.v44336, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove60), (EN.Certificate.SharedKeys.v44391, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove79), (EN.Certificate.SharedKeys.v44463, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (EN.Certificate.SharedKeys.v44396, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove89), (EN.Certificate.SharedKeys.v44468, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove62), (EN.Certificate.SharedKeys.v44512, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove80), (EN.Certificate.SharedKeys.v44567, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12101 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-190223) 16777216, #[(⟨6, 5875, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12103, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove31), (EN.Certificate.SharedKeys.v22610, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove106), (EN.Certificate.SharedKeys.v23368, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove40), (EN.Certificate.SharedKeys.v28220, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove69), (EN.Certificate.SharedKeys.v31074, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove41), (EN.Certificate.SharedKeys.v28255, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove105), (EN.Certificate.SharedKeys.v31094, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove42), (EN.Certificate.SharedKeys.v35183, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove70), (EN.Certificate.SharedKeys.v37972, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove43), (EN.Certificate.SharedKeys.v30765, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove84), (EN.Certificate.SharedKeys.v31174, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove44), (EN.Certificate.SharedKeys.v37897, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove71), (EN.Certificate.SharedKeys.v38048, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove45), (EN.Certificate.SharedKeys.v37918, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove85), (EN.Certificate.SharedKeys.v38061, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove46), (EN.Certificate.SharedKeys.v43672, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove72), (EN.Certificate.SharedKeys.v43697, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove47), (EN.Certificate.SharedKeys.v38393, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove92), (EN.Certificate.SharedKeys.v43970, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove56), (EN.Certificate.SharedKeys.v40933, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove77), (EN.Certificate.SharedKeys.v44222, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove102), (EN.Certificate.SharedKeys.v40948, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove93), (EN.Certificate.SharedKeys.v44227, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove58), (EN.Certificate.SharedKeys.v41530, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove78), (EN.Certificate.SharedKeys.v44290, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove59), (EN.Certificate.SharedKeys.v44311, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove88), (EN.Certificate.SharedKeys.v44336, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove60), (EN.Certificate.SharedKeys.v44391, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove79), (EN.Certificate.SharedKeys.v44463, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (EN.Certificate.SharedKeys.v44396, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove89), (EN.Certificate.SharedKeys.v44468, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove62), (EN.Certificate.SharedKeys.v44512, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove80), (EN.Certificate.SharedKeys.v44567, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12101 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-69283) 2097152, #[(⟨6, 5875, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48112, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12102, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove31), (EN.Certificate.SharedKeys.v30880, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove90), (EN.Certificate.SharedKeys.v43770, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove48), (EN.Certificate.SharedKeys.v32427, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove73), (EN.Certificate.SharedKeys.v43912, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove49), (EN.Certificate.SharedKeys.v32459, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove91), (EN.Certificate.SharedKeys.v43917, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove50), (EN.Certificate.SharedKeys.v35479, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove74), (EN.Certificate.SharedKeys.v44172, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove51), (EN.Certificate.SharedKeys.v38353, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove86), (EN.Certificate.SharedKeys.v43959, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove52), (EN.Certificate.SharedKeys.v40911, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove103), (EN.Certificate.SharedKeys.v44216, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove100), (EN.Certificate.SharedKeys.v40938, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove87), (EN.Certificate.SharedKeys.v44225, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove101), (EN.Certificate.SharedKeys.v41500, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove76), (EN.Certificate.SharedKeys.v44285, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (EN.Certificate.SharedKeys.v38393, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove92), (EN.Certificate.SharedKeys.v43970, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove56), (EN.Certificate.SharedKeys.v40933, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove77), (EN.Certificate.SharedKeys.v44222, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove102), (EN.Certificate.SharedKeys.v40948, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove93), (EN.Certificate.SharedKeys.v44227, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove58), (EN.Certificate.SharedKeys.v41530, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove78), (EN.Certificate.SharedKeys.v44290, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove59), (EN.Certificate.SharedKeys.v44311, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove88), (EN.Certificate.SharedKeys.v44336, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove60), (EN.Certificate.SharedKeys.v44391, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove79), (EN.Certificate.SharedKeys.v44463, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (EN.Certificate.SharedKeys.v44396, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove89), (EN.Certificate.SharedKeys.v44468, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove62), (EN.Certificate.SharedKeys.v44512, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove80), (EN.Certificate.SharedKeys.v44567, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03357 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-271163) 33554432, #[(⟨5, 255, 1, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5875, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7167, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8157, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03358, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove0), (EN.Certificate.SharedKeys.v12113, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove1), (EN.Certificate.SharedKeys.v13244, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove2), (EN.Certificate.SharedKeys.v13374, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove3), (EN.Certificate.SharedKeys.v14565, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove4), (EN.Certificate.SharedKeys.v13886, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove5), (EN.Certificate.SharedKeys.v14909, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove94), (EN.Certificate.SharedKeys.v15059, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove7), (EN.Certificate.SharedKeys.v15309, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove8), (EN.Certificate.SharedKeys.v13886, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove9), (EN.Certificate.SharedKeys.v14909, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove107), (EN.Certificate.SharedKeys.v15059, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove11), (EN.Certificate.SharedKeys.v15309, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove12), (EN.Certificate.SharedKeys.v15459, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove13), (EN.Certificate.SharedKeys.v15572, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove14), (EN.Certificate.SharedKeys.v15640, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove15), (EN.Certificate.SharedKeys.v15745, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03357 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (6325) 4194304, #[(⟨5, 255, 1, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7103, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2047, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7167, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6015, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03368, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove0), (EN.Certificate.SharedKeys.v06864, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove18), (EN.Certificate.SharedKeys.v08164, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove19), (EN.Certificate.SharedKeys.v10740, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove96), (EN.Certificate.SharedKeys.v11643, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove21), (EN.Certificate.SharedKeys.v10740, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove108), (EN.Certificate.SharedKeys.v11643, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove23), (EN.Certificate.SharedKeys.v14110, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove24), (EN.Certificate.SharedKeys.v14426, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove25), (EN.Certificate.SharedKeys.v13244, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove2), (EN.Certificate.SharedKeys.v14565, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove4), (EN.Certificate.SharedKeys.v14909, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove94), (EN.Certificate.SharedKeys.v15309, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove8), (EN.Certificate.SharedKeys.v14909, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove107), (EN.Certificate.SharedKeys.v15309, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove12), (EN.Certificate.SharedKeys.v15572, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove14), (EN.Certificate.SharedKeys.v15745, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03357 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1267553) 67108864, #[(⟨5, 255, 1, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 767, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2047, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7167, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6015, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03364, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove0), (EN.Certificate.SharedKeys.v06975, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove97), (EN.Certificate.SharedKeys.v08164, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove19), (EN.Certificate.SharedKeys.v10878, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove28), (EN.Certificate.SharedKeys.v11643, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove21), (EN.Certificate.SharedKeys.v10878, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove98), (EN.Certificate.SharedKeys.v11643, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove23), (EN.Certificate.SharedKeys.v14249, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove30), (EN.Certificate.SharedKeys.v14426, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove25), (EN.Certificate.SharedKeys.v13374, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove3), (EN.Certificate.SharedKeys.v14565, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove4), (EN.Certificate.SharedKeys.v15059, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove7), (EN.Certificate.SharedKeys.v15309, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove8), (EN.Certificate.SharedKeys.v15059, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove11), (EN.Certificate.SharedKeys.v15309, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove12), (EN.Certificate.SharedKeys.v15640, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove15), (EN.Certificate.SharedKeys.v15745, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03357 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-148289) 67108864, #[(⟨5, 255, 1, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03360, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove26), (EN.Certificate.SharedKeys.v08944, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove27), (EN.Certificate.SharedKeys.v10740, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove96), (EN.Certificate.SharedKeys.v10878, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove28), (EN.Certificate.SharedKeys.v11643, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove21), (EN.Certificate.SharedKeys.v13421, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove29), (EN.Certificate.SharedKeys.v14110, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove24), (EN.Certificate.SharedKeys.v14249, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove30), (EN.Certificate.SharedKeys.v14426, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove25), (EN.Certificate.SharedKeys.v13886, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove5), (EN.Certificate.SharedKeys.v14909, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove94), (EN.Certificate.SharedKeys.v15059, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove7), (EN.Certificate.SharedKeys.v15309, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove8), (EN.Certificate.SharedKeys.v15459, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove13), (EN.Certificate.SharedKeys.v15572, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove14), (EN.Certificate.SharedKeys.v15640, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove15), (EN.Certificate.SharedKeys.v15745, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-148289) 67108864, #[(⟨5, 255, 1, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12108 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-566711) 67108864, #[(⟨6, 5875, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376057, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12113, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove31), (EN.Certificate.SharedKeys.v21588, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove32), (EN.Certificate.SharedKeys.v23316, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove33), (EN.Certificate.SharedKeys.v23325, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove34), (EN.Certificate.SharedKeys.v30965, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove35), (EN.Certificate.SharedKeys.v23357, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove36), (EN.Certificate.SharedKeys.v31061, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove37), (EN.Certificate.SharedKeys.v31088, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove38), (EN.Certificate.SharedKeys.v37960, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove39), (EN.Certificate.SharedKeys.v23357, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove40), (EN.Certificate.SharedKeys.v31061, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove41), (EN.Certificate.SharedKeys.v31088, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove42), (EN.Certificate.SharedKeys.v37960, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove43), (EN.Certificate.SharedKeys.v31177, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove44), (EN.Certificate.SharedKeys.v38049, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove45), (EN.Certificate.SharedKeys.v38063, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove46), (EN.Certificate.SharedKeys.v43698, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove47), (EN.Certificate.SharedKeys.v43771, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove48), (EN.Certificate.SharedKeys.v43913, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove49), (EN.Certificate.SharedKeys.v43918, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove50), (EN.Certificate.SharedKeys.v44173, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove51), (EN.Certificate.SharedKeys.v43963, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove52), (EN.Certificate.SharedKeys.v44218, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove100), (EN.Certificate.SharedKeys.v44226, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove54), (EN.Certificate.SharedKeys.v44286, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (EN.Certificate.SharedKeys.v43963, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove56), (EN.Certificate.SharedKeys.v44218, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove102), (EN.Certificate.SharedKeys.v44226, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove58), (EN.Certificate.SharedKeys.v44286, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove59), (EN.Certificate.SharedKeys.v44337, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove109), (EN.Certificate.SharedKeys.v44464, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (EN.Certificate.SharedKeys.v44469, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove62), (EN.Certificate.SharedKeys.v44568, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12108 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (218217) 33554432, #[(⟨6, 5875, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376058, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12112, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove31), (EN.Certificate.SharedKeys.v22005, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove65), (EN.Certificate.SharedKeys.v23316, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove33), (EN.Certificate.SharedKeys.v25348, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove66), (EN.Certificate.SharedKeys.v30965, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove35), (EN.Certificate.SharedKeys.v28193, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove67), (EN.Certificate.SharedKeys.v31061, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove37), (EN.Certificate.SharedKeys.v35171, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove68), (EN.Certificate.SharedKeys.v37960, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove39), (EN.Certificate.SharedKeys.v28193, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove69), (EN.Certificate.SharedKeys.v31061, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove41), (EN.Certificate.SharedKeys.v35171, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove70), (EN.Certificate.SharedKeys.v37960, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove43), (EN.Certificate.SharedKeys.v37898, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove71), (EN.Certificate.SharedKeys.v38049, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove45), (EN.Certificate.SharedKeys.v43673, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove72), (EN.Certificate.SharedKeys.v43698, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove47), (EN.Certificate.SharedKeys.v32428, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove73), (EN.Certificate.SharedKeys.v43913, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove49), (EN.Certificate.SharedKeys.v35480, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove74), (EN.Certificate.SharedKeys.v44173, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove51), (EN.Certificate.SharedKeys.v40915, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove103), (EN.Certificate.SharedKeys.v44218, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove100), (EN.Certificate.SharedKeys.v41503, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove76), (EN.Certificate.SharedKeys.v44286, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (EN.Certificate.SharedKeys.v40915, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove110), (EN.Certificate.SharedKeys.v44218, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove102), (EN.Certificate.SharedKeys.v41503, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove78), (EN.Certificate.SharedKeys.v44286, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove59), (EN.Certificate.SharedKeys.v44392, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove79), (EN.Certificate.SharedKeys.v44464, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (EN.Certificate.SharedKeys.v44513, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove80), (EN.Certificate.SharedKeys.v44568, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12108 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-950697) 67108864, #[(⟨6, 5875, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39535, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376058, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12111, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove31), (EN.Certificate.SharedKeys.v22025, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove104), (EN.Certificate.SharedKeys.v23325, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove34), (EN.Certificate.SharedKeys.v25348, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove66), (EN.Certificate.SharedKeys.v30965, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove35), (EN.Certificate.SharedKeys.v28240, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove83), (EN.Certificate.SharedKeys.v31088, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove38), (EN.Certificate.SharedKeys.v35171, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove68), (EN.Certificate.SharedKeys.v37960, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove39), (EN.Certificate.SharedKeys.v28240, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove105), (EN.Certificate.SharedKeys.v31088, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove42), (EN.Certificate.SharedKeys.v35171, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove70), (EN.Certificate.SharedKeys.v37960, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove43), (EN.Certificate.SharedKeys.v37920, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove85), (EN.Certificate.SharedKeys.v38063, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove46), (EN.Certificate.SharedKeys.v43673, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove72), (EN.Certificate.SharedKeys.v43698, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove47), (EN.Certificate.SharedKeys.v32460, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove91), (EN.Certificate.SharedKeys.v43918, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove50), (EN.Certificate.SharedKeys.v35480, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove74), (EN.Certificate.SharedKeys.v44173, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove51), (EN.Certificate.SharedKeys.v40940, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove87), (EN.Certificate.SharedKeys.v44226, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove54), (EN.Certificate.SharedKeys.v41503, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove76), (EN.Certificate.SharedKeys.v44286, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (EN.Certificate.SharedKeys.v40940, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove93), (EN.Certificate.SharedKeys.v44226, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove58), (EN.Certificate.SharedKeys.v41503, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove78), (EN.Certificate.SharedKeys.v44286, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove59), (EN.Certificate.SharedKeys.v44397, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove89), (EN.Certificate.SharedKeys.v44469, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove62), (EN.Certificate.SharedKeys.v44513, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove80), (EN.Certificate.SharedKeys.v44568, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12108 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-529145) 67108864, #[(⟨6, 5875, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12110, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove81), (EN.Certificate.SharedKeys.v22586, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove82), (EN.Certificate.SharedKeys.v23357, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove36), (EN.Certificate.SharedKeys.v28193, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove67), (EN.Certificate.SharedKeys.v31061, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove37), (EN.Certificate.SharedKeys.v28240, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove83), (EN.Certificate.SharedKeys.v31088, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove38), (EN.Certificate.SharedKeys.v35171, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove68), (EN.Certificate.SharedKeys.v37960, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove39), (EN.Certificate.SharedKeys.v30768, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove84), (EN.Certificate.SharedKeys.v31177, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove44), (EN.Certificate.SharedKeys.v37898, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove71), (EN.Certificate.SharedKeys.v38049, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove45), (EN.Certificate.SharedKeys.v37920, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove85), (EN.Certificate.SharedKeys.v38063, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove46), (EN.Certificate.SharedKeys.v43673, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove72), (EN.Certificate.SharedKeys.v43698, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove47), (EN.Certificate.SharedKeys.v38361, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove86), (EN.Certificate.SharedKeys.v43963, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove52), (EN.Certificate.SharedKeys.v40915, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove103), (EN.Certificate.SharedKeys.v44218, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove100), (EN.Certificate.SharedKeys.v40940, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove87), (EN.Certificate.SharedKeys.v44226, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove54), (EN.Certificate.SharedKeys.v41503, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove76), (EN.Certificate.SharedKeys.v44286, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (EN.Certificate.SharedKeys.v44312, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove111), (EN.Certificate.SharedKeys.v44337, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove109), (EN.Certificate.SharedKeys.v44392, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove79), (EN.Certificate.SharedKeys.v44464, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (EN.Certificate.SharedKeys.v44397, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove89), (EN.Certificate.SharedKeys.v44469, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove62), (EN.Certificate.SharedKeys.v44513, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove80), (EN.Certificate.SharedKeys.v44568, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-529145) 67108864, #[(⟨6, 5875, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows14224
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14240

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12108 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-927389) 16777216, #[(⟨6, 5875, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48112, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120443, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120443, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376056, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12109, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove31), (EN.Certificate.SharedKeys.v30881, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove90), (EN.Certificate.SharedKeys.v43771, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove48), (EN.Certificate.SharedKeys.v32428, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove73), (EN.Certificate.SharedKeys.v43913, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove49), (EN.Certificate.SharedKeys.v32460, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove91), (EN.Certificate.SharedKeys.v43918, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove50), (EN.Certificate.SharedKeys.v35480, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove74), (EN.Certificate.SharedKeys.v44173, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove51), (EN.Certificate.SharedKeys.v38361, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove86), (EN.Certificate.SharedKeys.v43963, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove52), (EN.Certificate.SharedKeys.v40915, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove103), (EN.Certificate.SharedKeys.v44218, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove100), (EN.Certificate.SharedKeys.v40940, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove87), (EN.Certificate.SharedKeys.v44226, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove54), (EN.Certificate.SharedKeys.v41503, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove76), (EN.Certificate.SharedKeys.v44286, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (EN.Certificate.SharedKeys.v38361, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove92), (EN.Certificate.SharedKeys.v43963, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove56), (EN.Certificate.SharedKeys.v40915, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove110), (EN.Certificate.SharedKeys.v44218, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove102), (EN.Certificate.SharedKeys.v40940, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove93), (EN.Certificate.SharedKeys.v44226, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove58), (EN.Certificate.SharedKeys.v41503, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove78), (EN.Certificate.SharedKeys.v44286, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove59), (EN.Certificate.SharedKeys.v44312, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove111), (EN.Certificate.SharedKeys.v44337, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove109), (EN.Certificate.SharedKeys.v44392, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove79), (EN.Certificate.SharedKeys.v44464, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (EN.Certificate.SharedKeys.v44397, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove89), (EN.Certificate.SharedKeys.v44469, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove62), (EN.Certificate.SharedKeys.v44513, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove80), (EN.Certificate.SharedKeys.v44568, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03394 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1078503) 67108864, #[(⟨5, 255, 1, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5875, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6655, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7167, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 10, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7167, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03395, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove0), (EN.Certificate.SharedKeys.v12119, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove1), (EN.Certificate.SharedKeys.v13272, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove2), (EN.Certificate.SharedKeys.v13272, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove3), (EN.Certificate.SharedKeys.v14570, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove4), (EN.Certificate.SharedKeys.v13837, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove5), (EN.Certificate.SharedKeys.v14916, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove94), (EN.Certificate.SharedKeys.v14916, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove112), (EN.Certificate.SharedKeys.v15316, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove8), (EN.Certificate.SharedKeys.v14049, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove9), (EN.Certificate.SharedKeys.v15035, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove10), (EN.Certificate.SharedKeys.v15035, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove11), (EN.Certificate.SharedKeys.v15372, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove95), (EN.Certificate.SharedKeys.v15461, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove113), (EN.Certificate.SharedKeys.v15583, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove14), (EN.Certificate.SharedKeys.v15583, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove15), (EN.Certificate.SharedKeys.v15756, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03394 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1078543) 67108864, #[(⟨5, 255, 1, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03404, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove17), (EN.Certificate.SharedKeys.v06884, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove18), (EN.Certificate.SharedKeys.v08176, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove19), (EN.Certificate.SharedKeys.v10761, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove96), (EN.Certificate.SharedKeys.v11656, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove21), (EN.Certificate.SharedKeys.v10812, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove22), (EN.Certificate.SharedKeys.v11701, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove23), (EN.Certificate.SharedKeys.v14130, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove24), (EN.Certificate.SharedKeys.v14438, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove25), (EN.Certificate.SharedKeys.v13272, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove2), (EN.Certificate.SharedKeys.v14570, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove4), (EN.Certificate.SharedKeys.v14916, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove94), (EN.Certificate.SharedKeys.v15316, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove8), (EN.Certificate.SharedKeys.v15035, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove10), (EN.Certificate.SharedKeys.v15372, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove95), (EN.Certificate.SharedKeys.v15583, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove14), (EN.Certificate.SharedKeys.v15756, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1078543) 67108864, #[(⟨5, 255, 1, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03394 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1505261) 67108864, #[(⟨5, 255, 1, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1783, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7103, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2047, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8159, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6143, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03400, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove0), (EN.Certificate.SharedKeys.v08917, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove27), (EN.Certificate.SharedKeys.v10761, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove96), (EN.Certificate.SharedKeys.v10761, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove114), (EN.Certificate.SharedKeys.v11656, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove21), (EN.Certificate.SharedKeys.v13422, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove115), (EN.Certificate.SharedKeys.v14130, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove24), (EN.Certificate.SharedKeys.v14130, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove30), (EN.Certificate.SharedKeys.v14438, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove25), (EN.Certificate.SharedKeys.v13837, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove5), (EN.Certificate.SharedKeys.v14916, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove94), (EN.Certificate.SharedKeys.v14916, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove112), (EN.Certificate.SharedKeys.v15316, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove8), (EN.Certificate.SharedKeys.v15461, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove113), (EN.Certificate.SharedKeys.v15583, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove14), (EN.Certificate.SharedKeys.v15583, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove15), (EN.Certificate.SharedKeys.v15756, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03394 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-786001) 67108864, #[(⟨5, 255, 1, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1783, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 10, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7103, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2047, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8159, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6143, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03397, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove0), (EN.Certificate.SharedKeys.v09064, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove99), (EN.Certificate.SharedKeys.v10812, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove22), (EN.Certificate.SharedKeys.v10812, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove98), (EN.Certificate.SharedKeys.v11701, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove23), (EN.Certificate.SharedKeys.v13422, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove115), (EN.Certificate.SharedKeys.v14130, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove24), (EN.Certificate.SharedKeys.v14130, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove30), (EN.Certificate.SharedKeys.v14438, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove25), (EN.Certificate.SharedKeys.v14049, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove9), (EN.Certificate.SharedKeys.v15035, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove10), (EN.Certificate.SharedKeys.v15035, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove11), (EN.Certificate.SharedKeys.v15372, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove95), (EN.Certificate.SharedKeys.v15461, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove113), (EN.Certificate.SharedKeys.v15583, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove14), (EN.Certificate.SharedKeys.v15583, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove15), (EN.Certificate.SharedKeys.v15756, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12114 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2418433) 67108864, #[(⟨6, 5875, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48115, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375783, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376039, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12119, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove31), (EN.Certificate.SharedKeys.v21589, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove32), (EN.Certificate.SharedKeys.v23318, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove33), (EN.Certificate.SharedKeys.v23318, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove34), (EN.Certificate.SharedKeys.v30967, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove35), (EN.Certificate.SharedKeys.v23353, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove36), (EN.Certificate.SharedKeys.v31063, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove37), (EN.Certificate.SharedKeys.v31063, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove38), (EN.Certificate.SharedKeys.v37961, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove39), (EN.Certificate.SharedKeys.v23369, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove40), (EN.Certificate.SharedKeys.v31079, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove41), (EN.Certificate.SharedKeys.v31079, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove42), (EN.Certificate.SharedKeys.v37973, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove43), (EN.Certificate.SharedKeys.v31175, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove44), (EN.Certificate.SharedKeys.v38052, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove45), (EN.Certificate.SharedKeys.v38052, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove46), (EN.Certificate.SharedKeys.v43699, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove47), (EN.Certificate.SharedKeys.v43772, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove48), (EN.Certificate.SharedKeys.v43914, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove49), (EN.Certificate.SharedKeys.v43914, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove50), (EN.Certificate.SharedKeys.v44174, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove51), (EN.Certificate.SharedKeys.v43960, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove52), (EN.Certificate.SharedKeys.v44219, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove100), (EN.Certificate.SharedKeys.v44219, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove101), (EN.Certificate.SharedKeys.v44287, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (EN.Certificate.SharedKeys.v43971, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove56), (EN.Certificate.SharedKeys.v44224, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove57), (EN.Certificate.SharedKeys.v44224, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove58), (EN.Certificate.SharedKeys.v44291, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove59), (EN.Certificate.SharedKeys.v44337, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove60), (EN.Certificate.SharedKeys.v44465, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (EN.Certificate.SharedKeys.v44465, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove62), (EN.Certificate.SharedKeys.v44569, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12114 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-173301) 33554432, #[(⟨6, 5875, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12118, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove64), (EN.Certificate.SharedKeys.v22009, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove65), (EN.Certificate.SharedKeys.v23318, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove33), (EN.Certificate.SharedKeys.v25350, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove66), (EN.Certificate.SharedKeys.v30967, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove35), (EN.Certificate.SharedKeys.v28195, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove67), (EN.Certificate.SharedKeys.v31063, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove37), (EN.Certificate.SharedKeys.v35172, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove68), (EN.Certificate.SharedKeys.v37961, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove39), (EN.Certificate.SharedKeys.v28227, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove69), (EN.Certificate.SharedKeys.v31079, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove41), (EN.Certificate.SharedKeys.v35185, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove70), (EN.Certificate.SharedKeys.v37973, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove43), (EN.Certificate.SharedKeys.v37902, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove71), (EN.Certificate.SharedKeys.v38052, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove45), (EN.Certificate.SharedKeys.v43674, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove72), (EN.Certificate.SharedKeys.v43699, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove47), (EN.Certificate.SharedKeys.v32433, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove73), (EN.Certificate.SharedKeys.v43914, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove49), (EN.Certificate.SharedKeys.v35482, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove74), (EN.Certificate.SharedKeys.v44174, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove51), (EN.Certificate.SharedKeys.v40916, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove103), (EN.Certificate.SharedKeys.v44219, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove100), (EN.Certificate.SharedKeys.v41504, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove76), (EN.Certificate.SharedKeys.v44287, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (EN.Certificate.SharedKeys.v40936, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove77), (EN.Certificate.SharedKeys.v44224, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove57), (EN.Certificate.SharedKeys.v41531, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove78), (EN.Certificate.SharedKeys.v44291, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove59), (EN.Certificate.SharedKeys.v44393, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove79), (EN.Certificate.SharedKeys.v44465, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (EN.Certificate.SharedKeys.v44514, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove80), (EN.Certificate.SharedKeys.v44569, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-173301) 33554432, #[(⟨6, 5875, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12114 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1319193) 67108864, #[(⟨6, 5875, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39662, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113657, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375779, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12117, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove31), (EN.Certificate.SharedKeys.v22579, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove82), (EN.Certificate.SharedKeys.v23353, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove36), (EN.Certificate.SharedKeys.v28195, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove67), (EN.Certificate.SharedKeys.v31063, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove37), (EN.Certificate.SharedKeys.v28195, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove83), (EN.Certificate.SharedKeys.v31063, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove38), (EN.Certificate.SharedKeys.v35172, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove68), (EN.Certificate.SharedKeys.v37961, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove39), (EN.Certificate.SharedKeys.v30766, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove84), (EN.Certificate.SharedKeys.v31175, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove44), (EN.Certificate.SharedKeys.v37902, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove71), (EN.Certificate.SharedKeys.v38052, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove45), (EN.Certificate.SharedKeys.v37902, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove85), (EN.Certificate.SharedKeys.v38052, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove46), (EN.Certificate.SharedKeys.v43674, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove72), (EN.Certificate.SharedKeys.v43699, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove47), (EN.Certificate.SharedKeys.v38354, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove86), (EN.Certificate.SharedKeys.v43960, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove52), (EN.Certificate.SharedKeys.v40916, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove103), (EN.Certificate.SharedKeys.v44219, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove100), (EN.Certificate.SharedKeys.v40916, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove116), (EN.Certificate.SharedKeys.v44219, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove101), (EN.Certificate.SharedKeys.v41504, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove76), (EN.Certificate.SharedKeys.v44287, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (EN.Certificate.SharedKeys.v44312, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove88), (EN.Certificate.SharedKeys.v44337, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove60), (EN.Certificate.SharedKeys.v44393, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove79), (EN.Certificate.SharedKeys.v44465, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (EN.Certificate.SharedKeys.v44393, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove89), (EN.Certificate.SharedKeys.v44465, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove62), (EN.Certificate.SharedKeys.v44514, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove80), (EN.Certificate.SharedKeys.v44569, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12114 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (477971) 67108864, #[(⟨6, 5875, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113657, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375779, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12116, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove31), (EN.Certificate.SharedKeys.v22611, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove106), (EN.Certificate.SharedKeys.v23369, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove40), (EN.Certificate.SharedKeys.v28227, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove69), (EN.Certificate.SharedKeys.v31079, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove41), (EN.Certificate.SharedKeys.v28227, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove105), (EN.Certificate.SharedKeys.v31079, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove42), (EN.Certificate.SharedKeys.v35185, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove70), (EN.Certificate.SharedKeys.v37973, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove43), (EN.Certificate.SharedKeys.v30766, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove84), (EN.Certificate.SharedKeys.v31175, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove44), (EN.Certificate.SharedKeys.v37902, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove71), (EN.Certificate.SharedKeys.v38052, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove45), (EN.Certificate.SharedKeys.v37902, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove85), (EN.Certificate.SharedKeys.v38052, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove46), (EN.Certificate.SharedKeys.v43674, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove72), (EN.Certificate.SharedKeys.v43699, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove47), (EN.Certificate.SharedKeys.v38394, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove92), (EN.Certificate.SharedKeys.v43971, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove56), (EN.Certificate.SharedKeys.v40936, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove77), (EN.Certificate.SharedKeys.v44224, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove57), (EN.Certificate.SharedKeys.v40936, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove93), (EN.Certificate.SharedKeys.v44224, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove58), (EN.Certificate.SharedKeys.v41531, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove78), (EN.Certificate.SharedKeys.v44291, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove59), (EN.Certificate.SharedKeys.v44312, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove88), (EN.Certificate.SharedKeys.v44337, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove60), (EN.Certificate.SharedKeys.v44393, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove79), (EN.Certificate.SharedKeys.v44465, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (EN.Certificate.SharedKeys.v44393, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove89), (EN.Certificate.SharedKeys.v44465, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove62), (EN.Certificate.SharedKeys.v44514, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove80), (EN.Certificate.SharedKeys.v44569, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12114 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-410115) 33554432, #[(⟨6, 5875, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48112, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59325, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12115, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove31), (EN.Certificate.SharedKeys.v30883, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove90), (EN.Certificate.SharedKeys.v43772, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove48), (EN.Certificate.SharedKeys.v32433, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove73), (EN.Certificate.SharedKeys.v43914, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove49), (EN.Certificate.SharedKeys.v32433, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove91), (EN.Certificate.SharedKeys.v43914, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove50), (EN.Certificate.SharedKeys.v35482, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove74), (EN.Certificate.SharedKeys.v44174, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove51), (EN.Certificate.SharedKeys.v38354, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove86), (EN.Certificate.SharedKeys.v43960, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove52), (EN.Certificate.SharedKeys.v40916, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove103), (EN.Certificate.SharedKeys.v44219, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove100), (EN.Certificate.SharedKeys.v40916, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove116), (EN.Certificate.SharedKeys.v44219, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove101), (EN.Certificate.SharedKeys.v41504, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove76), (EN.Certificate.SharedKeys.v44287, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (EN.Certificate.SharedKeys.v38394, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove92), (EN.Certificate.SharedKeys.v43971, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove56), (EN.Certificate.SharedKeys.v40936, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove77), (EN.Certificate.SharedKeys.v44224, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove57), (EN.Certificate.SharedKeys.v40936, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove93), (EN.Certificate.SharedKeys.v44224, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove58), (EN.Certificate.SharedKeys.v41531, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove78), (EN.Certificate.SharedKeys.v44291, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove59), (EN.Certificate.SharedKeys.v44312, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove88), (EN.Certificate.SharedKeys.v44337, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove60), (EN.Certificate.SharedKeys.v44393, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove79), (EN.Certificate.SharedKeys.v44465, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (EN.Certificate.SharedKeys.v44393, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove89), (EN.Certificate.SharedKeys.v44465, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove62), (EN.Certificate.SharedKeys.v44514, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove80), (EN.Certificate.SharedKeys.v44569, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03410 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1691017) 33554432, #[(⟨5, 255, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5875, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6655, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 11, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7103, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7167, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8157, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03411, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove0), (EN.Certificate.SharedKeys.v12124, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove1), (EN.Certificate.SharedKeys.v13279, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove2), (EN.Certificate.SharedKeys.v13279, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove117), (EN.Certificate.SharedKeys.v14579, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove4), (EN.Certificate.SharedKeys.v13893, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove5), (EN.Certificate.SharedKeys.v14944, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove94), (EN.Certificate.SharedKeys.v15023, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove7), (EN.Certificate.SharedKeys.v15333, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove8), (EN.Certificate.SharedKeys.v13893, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove118), (EN.Certificate.SharedKeys.v15023, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove10), (EN.Certificate.SharedKeys.v14944, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove119), (EN.Certificate.SharedKeys.v15333, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove120), (EN.Certificate.SharedKeys.v15472, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove13), (EN.Certificate.SharedKeys.v15590, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove14), (EN.Certificate.SharedKeys.v15590, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove121), (EN.Certificate.SharedKeys.v15762, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03410 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (205139) 67108864, #[(⟨5, 255, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7167, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1919, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03417, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove122), (EN.Certificate.SharedKeys.v06891, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove18), (EN.Certificate.SharedKeys.v08181, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove19), (EN.Certificate.SharedKeys.v10782, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove96), (EN.Certificate.SharedKeys.v11661, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove21), (EN.Certificate.SharedKeys.v10807, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove22), (EN.Certificate.SharedKeys.v11661, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove123), (EN.Certificate.SharedKeys.v14137, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove24), (EN.Certificate.SharedKeys.v14443, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove25), (EN.Certificate.SharedKeys.v13279, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove2), (EN.Certificate.SharedKeys.v14579, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove4), (EN.Certificate.SharedKeys.v14944, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove94), (EN.Certificate.SharedKeys.v15333, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove8), (EN.Certificate.SharedKeys.v15023, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove10), (EN.Certificate.SharedKeys.v15333, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove120), (EN.Certificate.SharedKeys.v15590, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove14), (EN.Certificate.SharedKeys.v15762, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03410 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (205139) 67108864, #[(⟨5, 255, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7167, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1919, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03417, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove122), (EN.Certificate.SharedKeys.v06891, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove18), (EN.Certificate.SharedKeys.v08181, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove19), (EN.Certificate.SharedKeys.v10782, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove96), (EN.Certificate.SharedKeys.v11661, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove21), (EN.Certificate.SharedKeys.v10807, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove22), (EN.Certificate.SharedKeys.v11661, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove123), (EN.Certificate.SharedKeys.v14137, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove24), (EN.Certificate.SharedKeys.v14443, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove25), (EN.Certificate.SharedKeys.v13279, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove2), (EN.Certificate.SharedKeys.v14579, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove4), (EN.Certificate.SharedKeys.v14944, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove94), (EN.Certificate.SharedKeys.v15333, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove8), (EN.Certificate.SharedKeys.v15023, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove10), (EN.Certificate.SharedKeys.v15333, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove120), (EN.Certificate.SharedKeys.v15590, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove14), (EN.Certificate.SharedKeys.v15762, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03410 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-758657) 67108864, #[(⟨5, 255, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1783, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8159, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6143, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03413, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove122), (EN.Certificate.SharedKeys.v08958, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove27), (EN.Certificate.SharedKeys.v10782, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove96), (EN.Certificate.SharedKeys.v10807, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove28), (EN.Certificate.SharedKeys.v11661, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove21), (EN.Certificate.SharedKeys.v13434, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove29), (EN.Certificate.SharedKeys.v14137, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove24), (EN.Certificate.SharedKeys.v14137, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove124), (EN.Certificate.SharedKeys.v14443, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove25), (EN.Certificate.SharedKeys.v13893, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove5), (EN.Certificate.SharedKeys.v14944, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove94), (EN.Certificate.SharedKeys.v15023, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove7), (EN.Certificate.SharedKeys.v15333, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove8), (EN.Certificate.SharedKeys.v15472, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove13), (EN.Certificate.SharedKeys.v15590, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove14), (EN.Certificate.SharedKeys.v15590, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove121), (EN.Certificate.SharedKeys.v15762, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14240
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14256

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03410 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-758657) 67108864, #[(⟨5, 255, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1783, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8159, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6143, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03413, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove122), (EN.Certificate.SharedKeys.v08958, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove27), (EN.Certificate.SharedKeys.v10782, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove96), (EN.Certificate.SharedKeys.v10807, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove28), (EN.Certificate.SharedKeys.v11661, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove21), (EN.Certificate.SharedKeys.v13434, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove29), (EN.Certificate.SharedKeys.v14137, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove24), (EN.Certificate.SharedKeys.v14137, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove124), (EN.Certificate.SharedKeys.v14443, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove25), (EN.Certificate.SharedKeys.v13893, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove5), (EN.Certificate.SharedKeys.v14944, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove94), (EN.Certificate.SharedKeys.v15023, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove7), (EN.Certificate.SharedKeys.v15333, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove8), (EN.Certificate.SharedKeys.v15472, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove13), (EN.Certificate.SharedKeys.v15590, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove14), (EN.Certificate.SharedKeys.v15590, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove121), (EN.Certificate.SharedKeys.v15762, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12120 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2667963) 67108864, #[(⟨6, 5875, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48115, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375783, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376039, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376057, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12124, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove31), (EN.Certificate.SharedKeys.v21590, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove32), (EN.Certificate.SharedKeys.v23319, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove33), (EN.Certificate.SharedKeys.v23319, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove125), (EN.Certificate.SharedKeys.v30968, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove35), (EN.Certificate.SharedKeys.v23358, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove36), (EN.Certificate.SharedKeys.v31066, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove37), (EN.Certificate.SharedKeys.v31076, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove38), (EN.Certificate.SharedKeys.v37963, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove39), (EN.Certificate.SharedKeys.v23358, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove126), (EN.Certificate.SharedKeys.v31076, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove41), (EN.Certificate.SharedKeys.v31066, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove42), (EN.Certificate.SharedKeys.v37963, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove127), (EN.Certificate.SharedKeys.v31178, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove44), (EN.Certificate.SharedKeys.v38053, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove45), (EN.Certificate.SharedKeys.v38053, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove128), (EN.Certificate.SharedKeys.v43700, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove47), (EN.Certificate.SharedKeys.v43773, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove48), (EN.Certificate.SharedKeys.v43915, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove49), (EN.Certificate.SharedKeys.v43915, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove129), (EN.Certificate.SharedKeys.v44175, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove51), (EN.Certificate.SharedKeys.v43964, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove52), (EN.Certificate.SharedKeys.v44221, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove100), (EN.Certificate.SharedKeys.v44223, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove101), (EN.Certificate.SharedKeys.v44288, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (EN.Certificate.SharedKeys.v43964, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove130), (EN.Certificate.SharedKeys.v44223, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove102), (EN.Certificate.SharedKeys.v44221, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove131), (EN.Certificate.SharedKeys.v44288, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove132), (EN.Certificate.SharedKeys.v44338, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove60), (EN.Certificate.SharedKeys.v44466, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (EN.Certificate.SharedKeys.v44466, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove133), (EN.Certificate.SharedKeys.v44570, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12120 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1354597) 33554432, #[(⟨6, 5875, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44463, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120443, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12123, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove134), (EN.Certificate.SharedKeys.v22010, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove65), (EN.Certificate.SharedKeys.v23319, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove33), (EN.Certificate.SharedKeys.v25351, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove66), (EN.Certificate.SharedKeys.v30968, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove35), (EN.Certificate.SharedKeys.v28200, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove67), (EN.Certificate.SharedKeys.v31066, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove37), (EN.Certificate.SharedKeys.v35174, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove68), (EN.Certificate.SharedKeys.v37963, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove39), (EN.Certificate.SharedKeys.v28222, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove69), (EN.Certificate.SharedKeys.v31076, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove41), (EN.Certificate.SharedKeys.v35174, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove135), (EN.Certificate.SharedKeys.v37963, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove127), (EN.Certificate.SharedKeys.v37904, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove71), (EN.Certificate.SharedKeys.v38053, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove45), (EN.Certificate.SharedKeys.v43675, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove72), (EN.Certificate.SharedKeys.v43700, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove47), (EN.Certificate.SharedKeys.v32434, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove73), (EN.Certificate.SharedKeys.v43915, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove49), (EN.Certificate.SharedKeys.v35483, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove74), (EN.Certificate.SharedKeys.v44175, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove51), (EN.Certificate.SharedKeys.v40920, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove103), (EN.Certificate.SharedKeys.v44221, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove100), (EN.Certificate.SharedKeys.v41507, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove76), (EN.Certificate.SharedKeys.v44288, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (EN.Certificate.SharedKeys.v40934, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove77), (EN.Certificate.SharedKeys.v44223, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove102), (EN.Certificate.SharedKeys.v41507, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove136), (EN.Certificate.SharedKeys.v44288, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove132), (EN.Certificate.SharedKeys.v44394, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove79), (EN.Certificate.SharedKeys.v44466, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (EN.Certificate.SharedKeys.v44515, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove80), (EN.Certificate.SharedKeys.v44570, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12120 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1354597) 33554432, #[(⟨6, 5875, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44463, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120443, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12123, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove134), (EN.Certificate.SharedKeys.v22010, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove65), (EN.Certificate.SharedKeys.v23319, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove33), (EN.Certificate.SharedKeys.v25351, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove66), (EN.Certificate.SharedKeys.v30968, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove35), (EN.Certificate.SharedKeys.v28200, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove67), (EN.Certificate.SharedKeys.v31066, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove37), (EN.Certificate.SharedKeys.v35174, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove68), (EN.Certificate.SharedKeys.v37963, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove39), (EN.Certificate.SharedKeys.v28222, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove69), (EN.Certificate.SharedKeys.v31076, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove41), (EN.Certificate.SharedKeys.v35174, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove135), (EN.Certificate.SharedKeys.v37963, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove127), (EN.Certificate.SharedKeys.v37904, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove71), (EN.Certificate.SharedKeys.v38053, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove45), (EN.Certificate.SharedKeys.v43675, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove72), (EN.Certificate.SharedKeys.v43700, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove47), (EN.Certificate.SharedKeys.v32434, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove73), (EN.Certificate.SharedKeys.v43915, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove49), (EN.Certificate.SharedKeys.v35483, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove74), (EN.Certificate.SharedKeys.v44175, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove51), (EN.Certificate.SharedKeys.v40920, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove103), (EN.Certificate.SharedKeys.v44221, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove100), (EN.Certificate.SharedKeys.v41507, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove76), (EN.Certificate.SharedKeys.v44288, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (EN.Certificate.SharedKeys.v40934, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove77), (EN.Certificate.SharedKeys.v44223, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove102), (EN.Certificate.SharedKeys.v41507, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove136), (EN.Certificate.SharedKeys.v44288, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove132), (EN.Certificate.SharedKeys.v44394, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove79), (EN.Certificate.SharedKeys.v44466, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (EN.Certificate.SharedKeys.v44515, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove80), (EN.Certificate.SharedKeys.v44570, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12120 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-175449) 2097152, #[(⟨6, 5875, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113657, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375779, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12122, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove134), (EN.Certificate.SharedKeys.v22587, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove82), (EN.Certificate.SharedKeys.v23358, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove36), (EN.Certificate.SharedKeys.v28200, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove67), (EN.Certificate.SharedKeys.v31066, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove37), (EN.Certificate.SharedKeys.v28222, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove83), (EN.Certificate.SharedKeys.v31076, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove38), (EN.Certificate.SharedKeys.v35174, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove68), (EN.Certificate.SharedKeys.v37963, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove39), (EN.Certificate.SharedKeys.v30769, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove84), (EN.Certificate.SharedKeys.v31178, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove44), (EN.Certificate.SharedKeys.v37904, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove71), (EN.Certificate.SharedKeys.v38053, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove45), (EN.Certificate.SharedKeys.v37904, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove137), (EN.Certificate.SharedKeys.v38053, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove128), (EN.Certificate.SharedKeys.v43675, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove72), (EN.Certificate.SharedKeys.v43700, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove47), (EN.Certificate.SharedKeys.v38363, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove86), (EN.Certificate.SharedKeys.v43964, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove52), (EN.Certificate.SharedKeys.v40920, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove103), (EN.Certificate.SharedKeys.v44221, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove100), (EN.Certificate.SharedKeys.v40934, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove87), (EN.Certificate.SharedKeys.v44223, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove101), (EN.Certificate.SharedKeys.v41507, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove76), (EN.Certificate.SharedKeys.v44288, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (EN.Certificate.SharedKeys.v44313, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove88), (EN.Certificate.SharedKeys.v44338, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove60), (EN.Certificate.SharedKeys.v44394, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove79), (EN.Certificate.SharedKeys.v44466, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (EN.Certificate.SharedKeys.v44394, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove138), (EN.Certificate.SharedKeys.v44466, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove133), (EN.Certificate.SharedKeys.v44515, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove80), (EN.Certificate.SharedKeys.v44570, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12120 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-175449) 2097152, #[(⟨6, 5875, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113657, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375779, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12122, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove134), (EN.Certificate.SharedKeys.v22587, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove82), (EN.Certificate.SharedKeys.v23358, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove36), (EN.Certificate.SharedKeys.v28200, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove67), (EN.Certificate.SharedKeys.v31066, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove37), (EN.Certificate.SharedKeys.v28222, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove83), (EN.Certificate.SharedKeys.v31076, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove38), (EN.Certificate.SharedKeys.v35174, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove68), (EN.Certificate.SharedKeys.v37963, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove39), (EN.Certificate.SharedKeys.v30769, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove84), (EN.Certificate.SharedKeys.v31178, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove44), (EN.Certificate.SharedKeys.v37904, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove71), (EN.Certificate.SharedKeys.v38053, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove45), (EN.Certificate.SharedKeys.v37904, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove137), (EN.Certificate.SharedKeys.v38053, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove128), (EN.Certificate.SharedKeys.v43675, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove72), (EN.Certificate.SharedKeys.v43700, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove47), (EN.Certificate.SharedKeys.v38363, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove86), (EN.Certificate.SharedKeys.v43964, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove52), (EN.Certificate.SharedKeys.v40920, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove103), (EN.Certificate.SharedKeys.v44221, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove100), (EN.Certificate.SharedKeys.v40934, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove87), (EN.Certificate.SharedKeys.v44223, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove101), (EN.Certificate.SharedKeys.v41507, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove76), (EN.Certificate.SharedKeys.v44288, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (EN.Certificate.SharedKeys.v44313, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove88), (EN.Certificate.SharedKeys.v44338, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove60), (EN.Certificate.SharedKeys.v44394, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove79), (EN.Certificate.SharedKeys.v44466, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (EN.Certificate.SharedKeys.v44394, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove138), (EN.Certificate.SharedKeys.v44466, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove133), (EN.Certificate.SharedKeys.v44515, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove80), (EN.Certificate.SharedKeys.v44570, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12120 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1082009) 4194304, #[(⟨6, 5875, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48112, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59325, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120443, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120443, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376043, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376056, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12121, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove31), (EN.Certificate.SharedKeys.v30884, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove90), (EN.Certificate.SharedKeys.v43773, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove48), (EN.Certificate.SharedKeys.v32434, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove73), (EN.Certificate.SharedKeys.v43915, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove49), (EN.Certificate.SharedKeys.v32434, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove139), (EN.Certificate.SharedKeys.v43915, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove129), (EN.Certificate.SharedKeys.v35483, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove74), (EN.Certificate.SharedKeys.v44175, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove51), (EN.Certificate.SharedKeys.v38363, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove86), (EN.Certificate.SharedKeys.v43964, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove52), (EN.Certificate.SharedKeys.v40920, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove103), (EN.Certificate.SharedKeys.v44221, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove100), (EN.Certificate.SharedKeys.v40934, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove87), (EN.Certificate.SharedKeys.v44223, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove101), (EN.Certificate.SharedKeys.v41507, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove76), (EN.Certificate.SharedKeys.v44288, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (EN.Certificate.SharedKeys.v38363, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove140), (EN.Certificate.SharedKeys.v43964, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove130), (EN.Certificate.SharedKeys.v40934, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove77), (EN.Certificate.SharedKeys.v44223, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove102), (EN.Certificate.SharedKeys.v40920, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove141), (EN.Certificate.SharedKeys.v44221, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove131), (EN.Certificate.SharedKeys.v41507, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove136), (EN.Certificate.SharedKeys.v44288, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove132), (EN.Certificate.SharedKeys.v44313, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove88), (EN.Certificate.SharedKeys.v44338, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove60), (EN.Certificate.SharedKeys.v44394, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove79), (EN.Certificate.SharedKeys.v44466, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (EN.Certificate.SharedKeys.v44394, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove138), (EN.Certificate.SharedKeys.v44466, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove133), (EN.Certificate.SharedKeys.v44515, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove80), (EN.Certificate.SharedKeys.v44570, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03444 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-172871) 16777216, #[(⟨5, 255, 1, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5875, 6, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 8, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03445, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove0), (EN.Certificate.SharedKeys.v12131, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove1), (EN.Certificate.SharedKeys.v13286, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove2), (EN.Certificate.SharedKeys.v13381, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove3), (EN.Certificate.SharedKeys.v14583, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove4), (EN.Certificate.SharedKeys.v13844, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove5), (EN.Certificate.SharedKeys.v14930, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove94), (EN.Certificate.SharedKeys.v15060, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove112), (EN.Certificate.SharedKeys.v15347, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove8), (EN.Certificate.SharedKeys.v13931, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove9), (EN.Certificate.SharedKeys.v15036, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove107), (EN.Certificate.SharedKeys.v15111, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove11), (EN.Certificate.SharedKeys.v15396, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove95), (EN.Certificate.SharedKeys.v15431, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove113), (EN.Certificate.SharedKeys.v15604, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove14), (EN.Certificate.SharedKeys.v15671, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove15), (EN.Certificate.SharedKeys.v15774, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03444 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-88117) 8388608, #[(⟨5, 255, 1, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03459, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove0), (EN.Certificate.SharedKeys.v06905, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove18), (EN.Certificate.SharedKeys.v08192, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove19), (EN.Certificate.SharedKeys.v10768, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove96), (EN.Certificate.SharedKeys.v11674, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove21), (EN.Certificate.SharedKeys.v10813, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove108), (EN.Certificate.SharedKeys.v11719, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove23), (EN.Certificate.SharedKeys.v14151, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove24), (EN.Certificate.SharedKeys.v14454, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove25), (EN.Certificate.SharedKeys.v13286, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove2), (EN.Certificate.SharedKeys.v14583, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove4), (EN.Certificate.SharedKeys.v14930, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove94), (EN.Certificate.SharedKeys.v15347, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove8), (EN.Certificate.SharedKeys.v15036, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove107), (EN.Certificate.SharedKeys.v15396, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove95), (EN.Certificate.SharedKeys.v15604, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove14), (EN.Certificate.SharedKeys.v15774, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03444 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-271393) 8388608, #[(⟨5, 255, 1, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 767, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03454, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove0), (EN.Certificate.SharedKeys.v06988, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove97), (EN.Certificate.SharedKeys.v08192, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove19), (EN.Certificate.SharedKeys.v10879, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove114), (EN.Certificate.SharedKeys.v11674, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove21), (EN.Certificate.SharedKeys.v10906, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove98), (EN.Certificate.SharedKeys.v11719, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove23), (EN.Certificate.SharedKeys.v14262, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove30), (EN.Certificate.SharedKeys.v14454, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove25), (EN.Certificate.SharedKeys.v13381, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove3), (EN.Certificate.SharedKeys.v14583, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove4), (EN.Certificate.SharedKeys.v15060, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove112), (EN.Certificate.SharedKeys.v15347, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove8), (EN.Certificate.SharedKeys.v15111, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove11), (EN.Certificate.SharedKeys.v15396, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove95), (EN.Certificate.SharedKeys.v15671, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove15), (EN.Certificate.SharedKeys.v15774, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03444 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-542063) 16777216, #[(⟨5, 255, 1, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 7, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1783, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03450, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove0), (EN.Certificate.SharedKeys.v08923, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove27), (EN.Certificate.SharedKeys.v10768, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove96), (EN.Certificate.SharedKeys.v10879, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove114), (EN.Certificate.SharedKeys.v11674, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove21), (EN.Certificate.SharedKeys.v13396, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove115), (EN.Certificate.SharedKeys.v14151, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove24), (EN.Certificate.SharedKeys.v14262, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove30), (EN.Certificate.SharedKeys.v14454, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove25), (EN.Certificate.SharedKeys.v13844, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove5), (EN.Certificate.SharedKeys.v14930, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove94), (EN.Certificate.SharedKeys.v15060, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove112), (EN.Certificate.SharedKeys.v15347, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove8), (EN.Certificate.SharedKeys.v15431, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove113), (EN.Certificate.SharedKeys.v15604, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove14), (EN.Certificate.SharedKeys.v15671, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove15), (EN.Certificate.SharedKeys.v15774, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03444 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-569861) 67108864, #[(⟨5, 255, 1, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 255, 1, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1783, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03447, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove0), (EN.Certificate.SharedKeys.v08990, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove99), (EN.Certificate.SharedKeys.v10813, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove108), (EN.Certificate.SharedKeys.v10906, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove98), (EN.Certificate.SharedKeys.v11719, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove23), (EN.Certificate.SharedKeys.v13396, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove115), (EN.Certificate.SharedKeys.v14151, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove24), (EN.Certificate.SharedKeys.v14262, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove30), (EN.Certificate.SharedKeys.v14454, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove25), (EN.Certificate.SharedKeys.v13931, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove9), (EN.Certificate.SharedKeys.v15036, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove107), (EN.Certificate.SharedKeys.v15111, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove11), (EN.Certificate.SharedKeys.v15396, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove95), (EN.Certificate.SharedKeys.v15431, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove113), (EN.Certificate.SharedKeys.v15604, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove14), (EN.Certificate.SharedKeys.v15671, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove15), (EN.Certificate.SharedKeys.v15774, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12125 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-972665) 67108864, #[(⟨6, 5875, 6, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 6, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375847, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 13, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12131, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove31), (EN.Certificate.SharedKeys.v21591, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove32), (EN.Certificate.SharedKeys.v23320, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove33), (EN.Certificate.SharedKeys.v23326, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove34), (EN.Certificate.SharedKeys.v30970, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove35), (EN.Certificate.SharedKeys.v23354, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove36), (EN.Certificate.SharedKeys.v31064, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove37), (EN.Certificate.SharedKeys.v31086, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove38), (EN.Certificate.SharedKeys.v37965, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove39), (EN.Certificate.SharedKeys.v23362, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove40), (EN.Certificate.SharedKeys.v31077, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove41), (EN.Certificate.SharedKeys.v31091, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove42), (EN.Certificate.SharedKeys.v37975, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove43), (EN.Certificate.SharedKeys.v31171, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove44), (EN.Certificate.SharedKeys.v38051, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove45), (EN.Certificate.SharedKeys.v38060, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove46), (EN.Certificate.SharedKeys.v43701, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove47), (EN.Certificate.SharedKeys.v43774, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove48), (EN.Certificate.SharedKeys.v43916, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove49), (EN.Certificate.SharedKeys.v43919, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove50), (EN.Certificate.SharedKeys.v44176, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove51), (EN.Certificate.SharedKeys.v43961, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove52), (EN.Certificate.SharedKeys.v44220, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove100), (EN.Certificate.SharedKeys.v44226, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove101), (EN.Certificate.SharedKeys.v44289, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (EN.Certificate.SharedKeys.v43967, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove56), (EN.Certificate.SharedKeys.v44224, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove102), (EN.Certificate.SharedKeys.v44228, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove131), (EN.Certificate.SharedKeys.v44292, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove59), (EN.Certificate.SharedKeys.v44334, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove60), (EN.Certificate.SharedKeys.v44467, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (EN.Certificate.SharedKeys.v44470, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove62), (EN.Certificate.SharedKeys.v44571, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12125 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-643183) 33554432, #[(⟨6, 5875, 6, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 6, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 13, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12130, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove31), (EN.Certificate.SharedKeys.v22011, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove65), (EN.Certificate.SharedKeys.v23320, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove33), (EN.Certificate.SharedKeys.v25354, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove66), (EN.Certificate.SharedKeys.v30970, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove35), (EN.Certificate.SharedKeys.v28196, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove67), (EN.Certificate.SharedKeys.v31064, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove37), (EN.Certificate.SharedKeys.v35175, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove68), (EN.Certificate.SharedKeys.v37965, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove39), (EN.Certificate.SharedKeys.v28223, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove69), (EN.Certificate.SharedKeys.v31077, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove41), (EN.Certificate.SharedKeys.v35187, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove70), (EN.Certificate.SharedKeys.v37975, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove43), (EN.Certificate.SharedKeys.v37901, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove71), (EN.Certificate.SharedKeys.v38051, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove45), (EN.Certificate.SharedKeys.v43676, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove72), (EN.Certificate.SharedKeys.v43701, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove47), (EN.Certificate.SharedKeys.v32436, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove73), (EN.Certificate.SharedKeys.v43916, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove49), (EN.Certificate.SharedKeys.v35486, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove74), (EN.Certificate.SharedKeys.v44176, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove51), (EN.Certificate.SharedKeys.v40918, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove103), (EN.Certificate.SharedKeys.v44220, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove100), (EN.Certificate.SharedKeys.v41509, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove76), (EN.Certificate.SharedKeys.v44289, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (EN.Certificate.SharedKeys.v40936, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove110), (EN.Certificate.SharedKeys.v44224, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove102), (EN.Certificate.SharedKeys.v41533, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove78), (EN.Certificate.SharedKeys.v44292, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove59), (EN.Certificate.SharedKeys.v44395, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove79), (EN.Certificate.SharedKeys.v44467, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (EN.Certificate.SharedKeys.v44516, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove80), (EN.Certificate.SharedKeys.v44571, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12125 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1811423) 67108864, #[(⟨6, 5875, 6, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 6, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39535, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 13, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12129, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove31), (EN.Certificate.SharedKeys.v22026, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove104), (EN.Certificate.SharedKeys.v23326, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove34), (EN.Certificate.SharedKeys.v25354, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove66), (EN.Certificate.SharedKeys.v30970, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove35), (EN.Certificate.SharedKeys.v28236, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove83), (EN.Certificate.SharedKeys.v31086, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove38), (EN.Certificate.SharedKeys.v35175, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove68), (EN.Certificate.SharedKeys.v37965, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove39), (EN.Certificate.SharedKeys.v28245, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove105), (EN.Certificate.SharedKeys.v31091, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove42), (EN.Certificate.SharedKeys.v35187, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove70), (EN.Certificate.SharedKeys.v37975, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove43), (EN.Certificate.SharedKeys.v37916, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove85), (EN.Certificate.SharedKeys.v38060, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove46), (EN.Certificate.SharedKeys.v43676, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove72), (EN.Certificate.SharedKeys.v43701, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove47), (EN.Certificate.SharedKeys.v32462, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove91), (EN.Certificate.SharedKeys.v43919, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove50), (EN.Certificate.SharedKeys.v35486, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove74), (EN.Certificate.SharedKeys.v44176, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove51), (EN.Certificate.SharedKeys.v40940, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove116), (EN.Certificate.SharedKeys.v44226, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove101), (EN.Certificate.SharedKeys.v41509, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove76), (EN.Certificate.SharedKeys.v44289, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (EN.Certificate.SharedKeys.v40949, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove93), (EN.Certificate.SharedKeys.v44228, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove131), (EN.Certificate.SharedKeys.v41533, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove78), (EN.Certificate.SharedKeys.v44292, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove59), (EN.Certificate.SharedKeys.v44398, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove89), (EN.Certificate.SharedKeys.v44470, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove62), (EN.Certificate.SharedKeys.v44516, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove80), (EN.Certificate.SharedKeys.v44571, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12125 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1172313) 67108864, #[(⟨6, 5875, 6, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5875, 6, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39662, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376056, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12128, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove31), (EN.Certificate.SharedKeys.v22580, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove82), (EN.Certificate.SharedKeys.v23354, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove36), (EN.Certificate.SharedKeys.v28196, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove67), (EN.Certificate.SharedKeys.v31064, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove37), (EN.Certificate.SharedKeys.v28236, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove83), (EN.Certificate.SharedKeys.v31086, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove38), (EN.Certificate.SharedKeys.v35175, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove68), (EN.Certificate.SharedKeys.v37965, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove39), (EN.Certificate.SharedKeys.v30762, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove84), (EN.Certificate.SharedKeys.v31171, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove44), (EN.Certificate.SharedKeys.v37901, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove71), (EN.Certificate.SharedKeys.v38051, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove45), (EN.Certificate.SharedKeys.v37916, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove85), (EN.Certificate.SharedKeys.v38060, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove46), (EN.Certificate.SharedKeys.v43676, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove72), (EN.Certificate.SharedKeys.v43701, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove47), (EN.Certificate.SharedKeys.v38355, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove86), (EN.Certificate.SharedKeys.v43961, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove52), (EN.Certificate.SharedKeys.v40918, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove103), (EN.Certificate.SharedKeys.v44220, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove100), (EN.Certificate.SharedKeys.v40940, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove116), (EN.Certificate.SharedKeys.v44226, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove101), (EN.Certificate.SharedKeys.v41509, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove76), (EN.Certificate.SharedKeys.v44289, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove55), (EN.Certificate.SharedKeys.v44309, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove88), (EN.Certificate.SharedKeys.v44334, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove60), (EN.Certificate.SharedKeys.v44395, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove79), (EN.Certificate.SharedKeys.v44467, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove61), (EN.Certificate.SharedKeys.v44398, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove89), (EN.Certificate.SharedKeys.v44470, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove62), (EN.Certificate.SharedKeys.v44516, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove80), (EN.Certificate.SharedKeys.v44571, EN.Certificate.ReplayDegreeMaskMoves.Rows14208.maskMove63)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows14256
end
